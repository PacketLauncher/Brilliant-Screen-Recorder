# --------------------------------------------------
# SINGLE INSTANCE (before application initialization)
# --------------------------------------------------

if __name__ == "__main__":
    import ctypes
    import sys
    from ctypes import wintypes

    _mutex_api = ctypes.WinDLL("kernel32", use_last_error=True)
    _mutex_api.CreateMutexW.argtypes = (ctypes.c_void_p, wintypes.BOOL, wintypes.LPCWSTR)
    _mutex_api.CreateMutexW.restype = wintypes.HANDLE
    _mutex_api.CloseHandle.argtypes = (wintypes.HANDLE,)
    _mutex_api.CloseHandle.restype = wintypes.BOOL
    ctypes.set_last_error(0)
    _instance_mutex = _mutex_api.CreateMutexW(None, False, r"Local\PacketLauncher.BrilliantScreenRecorder")
    _mutex_error = ctypes.get_last_error()
    if not _instance_mutex:
        raise ctypes.WinError(_mutex_error)
    if _mutex_error == 183:  # ERROR_ALREADY_EXISTS
        _mutex_api.CloseHandle(_instance_mutex)
        sys.exit(0)
    # Keep the handle open for the entire process lifetime. Windows closes
    # it automatically on exit, including abnormal termination.

import os
import time
import wave
import tempfile
import threading
import subprocess
import ctypes
import tkinter as tk

from tkinter import filedialog, messagebox, ttk
import shutil

import cv2
import mss
import numpy as np
import win32gui
import win32con
import win32api

import pyaudiowpatch as pyaudio
import pystray

from PIL import Image, ImageDraw
from pynput import mouse
from pynput.mouse import Button
from pynput.keyboard import GlobalHotKeys, Listener, Key
from ctypes import wintypes
import queue
import json
import win32ui
import winreg
import sys


# --------------------------------------------------
# SETTINGS
# --------------------------------------------------

FPS = 60

# Make coordinates DPI-aware
try:
    if not ctypes.windll.user32.SetProcessDpiAwarenessContext(ctypes.c_void_p(-3)):
        ctypes.windll.user32.SetProcessDPIAware()
except Exception:
    pass


# --------------------------------------------------
# GLOBAL STATE
# --------------------------------------------------

selected_area = None

application_enabled = True
keyboard_shortcuts_enabled = True
recording = False
processing = False
exit_pending = False
processing_cancel = threading.Event()
progress_window = None
progress_value = None
paused = threading.Event()
stop_event = threading.Event()

record_thread = None
selection_listener = None
tray_icon = None

status_lock = threading.Lock()
frame_lock = threading.Lock()
clock_lock = threading.Lock()
clock_start = None
clock_elapsed = 0.0

def active_seconds():
    with clock_lock:
        return clock_elapsed + (time.perf_counter() - clock_start if clock_start is not None else 0.0)

def start_clock():
    global clock_start
    with clock_lock:
        if clock_start is None and not stop_event.is_set() and not paused.is_set():
            clock_start = time.perf_counter()

def pause_clock():
    global clock_start, clock_elapsed
    with clock_lock:
        if clock_start is not None:
            clock_elapsed += time.perf_counter() - clock_start
            clock_start = None

ui_queue = queue.Queue()
selecting = False
outline_windows = []
dim_windows = []
dim_area = None
outline_area = None
outline_color = None
hover_area = None
drag_origin = None
drag_desktop = None
ui_root = None


# --------------------------------------------------
# SCREEN / WINDOW SELECTION
# --------------------------------------------------

# Mouse settings (stored per Windows user)
DEFAULT_MOUSE = dict(capture=True, indicators=True, idle_indicators=True, diameter=30, opacity=50,
                     duration=150, layer="below", left="#ffff00",
                     right="#ff0000", middle="#0080ff")
settings_path = os.path.join(os.environ.get("APPDATA", os.path.expanduser("~")),
                             "BrilliantScreenRecorder", "mouse.json")
mouse_settings = DEFAULT_MOUSE.copy()
try:
    with open(settings_path, encoding="utf-8") as f:
        saved = json.load(f)
    for k, v in DEFAULT_MOUSE.items():
        if k in saved and type(saved[k]) is type(v):
            mouse_settings[k] = saved[k]
except (OSError, ValueError, TypeError):
    pass
click_lock = threading.Lock()
click_events = []
settings_window = None
media_windows = {}



MEDIA_DEFAULTS = dict(skip_ffmpeg_prompt=False, avi_fallback=False, intermediate="Automatic", source="FFmpeg encoders", vfw="", fps=60, video="libx264", container="mp4", crf=20,
                      preset="veryfast", audio="aac", bitrate=192,
                      sample_rate=0, channels=0, device="Default playback device", recording_device="None", playback_volume=100, recording_volume=100)
media_path = os.path.join(os.path.dirname(settings_path), "media.json")
media_settings = MEDIA_DEFAULTS.copy()
try:
    with open(media_path, encoding="utf-8") as f:
        saved_media = json.load(f)
    for k, v in MEDIA_DEFAULTS.items():
        if k in saved_media and type(saved_media[k]) is type(v):
            media_settings[k] = saved_media[k]
except (OSError, ValueError, TypeError):
    pass


def save_media():
    os.makedirs(os.path.dirname(media_path), exist_ok=True)
    with open(media_path, "w", encoding="utf-8") as f:
        json.dump(media_settings, f, indent=2)


ADDITIONAL_DEFAULTS = dict(theme="Follow Windows", auto=False, destination=os.path.join(os.path.expanduser("~"), "Videos", "Brilliant Screen Recorder"), fat32=False, scratch=tempfile.gettempdir(), last_save_folder="")
additional = ADDITIONAL_DEFAULTS.copy()
additional_path = os.path.join(os.path.dirname(settings_path), "additional.json")
try:
    with open(additional_path, encoding="utf-8") as f:
        saved = json.load(f)
    additional.update({k:v for k,v in saved.items() if k in additional and type(v) is type(additional[k])})
except (OSError, ValueError, TypeError):
    pass
for key in ('destination', 'scratch'):
    additional[key] = os.path.normpath(additional[key])
if additional['last_save_folder']:
    additional['last_save_folder'] = os.path.normpath(additional['last_save_folder'])
additional_window = None


def prompt_save_folder(options):
    folder = options.get('last_save_folder', '')
    return folder if folder and os.path.isdir(folder) else ADDITIONAL_DEFAULTS['destination']


def save_additional():
    os.makedirs(os.path.dirname(additional_path), exist_ok=True)
    with open(additional_path, 'w', encoding='utf-8') as f:
        json.dump(additional, f, indent=2)


# Native menu theme support (Windows 10 1903 and newer).
_theme_lock = threading.Lock()
_theme_applied = None
_theme_api = None


def windows_dark_mode():
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER,
                r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize") as key:
            return winreg.QueryValueEx(key, "AppsUseLightTheme")[0] == 0
    except OSError:
        return False


def apply_menu_theme(owner=None):
    global _theme_api, _theme_applied
    if sys.getwindowsversion().build < 18362:
        return
    preference = additional.get("theme", "Follow Windows")
    dark = windows_dark_mode() if preference not in ("Light", "Dark") else preference == "Dark"
    with _theme_lock:
        try:
            if _theme_api is None:
                dll = ctypes.WinDLL("uxtheme")
                preferred = dll[135]
                preferred.argtypes = [ctypes.c_int]
                preferred.restype = ctypes.c_int
                flush = dll[136]
                flush.argtypes = []
                flush.restype = None
                allow = dll[133]
                allow.argtypes = [wintypes.HWND, wintypes.BOOL]
                allow.restype = wintypes.BOOL
                _theme_api = (dll, preferred, flush, allow)
            _, preferred, flush, allow = _theme_api
            if _theme_applied != dark:
                preferred(2 if dark else 3)  # ForceDark / ForceLight
                flush()
                _theme_applied = dark
            if owner:
                allow(owner, dark)
        except (OSError, AttributeError, ValueError):
            # Unsupported builds retain the standard native menu.
            return


# Central dialog palette. Keep native light styles and custom dark ttk styles.
_dialog_theme_state = None
_dialog_light_theme = None
_dialog_fonts = {}
_dialog_indicator_images = {}
_dialog_metric_styles = set()


def dialog_dark():
    preference = additional.get('theme', 'Follow Windows')
    return windows_dark_mode() if preference == 'Follow Windows' else preference == 'Dark'


def configure_dialog_styles(dark):
    global _dialog_theme_state, _dialog_light_theme
    if _dialog_theme_state == dark:
        return
    style = ttk.Style(ui_root)
    if _dialog_light_theme is None:
        _dialog_light_theme = style.theme_use()
    for prefix in ('Webcam', 'Keys'):
        for kind in ('TLabel','TButton','TEntry','TCombobox','TSpinbox','TRadiobutton','TCheckbutton','TLabelframe.Label'):
            name = prefix + '.' + kind
            font = (style.configure(name) or {}).get('font')
            if font: _dialog_fonts[name] = font
    if dark:
        if 'BrilliantDark' not in style.theme_names():
            style.theme_create('BrilliantDark', parent='clam')
        style.theme_use('BrilliantDark')
        bg, fg, field, edge = '#202020', '#eeeeee', '#303030', '#626262'
        style.configure('.', background=bg, foreground=fg, fieldbackground=field,
                        bordercolor=edge, lightcolor=field, darkcolor=field,
                        troughcolor='#292929', arrowcolor=fg, selectbackground='#385d86', selectforeground='#ffffff')
        for name in ('TButton','TCombobox','TSpinbox','TEntry','TScrollbar','TCheckbutton','TRadiobutton'):
            style.configure(name, background=field if name in ('TButton','TScrollbar') else bg)
            style.map(name, foreground=[('disabled','#888888')],
                      background=[('disabled','#292929'),('pressed','#484848'),('active','#393939')],
                      fieldbackground=[('disabled','#292929'),('readonly',field)],
                      arrowcolor=[('disabled','#777777')])
        # Clam's label element must center button text within the native-sized button.
        style.configure('TButton', anchor='center', justify='center')
        style.map('TLabel', foreground=[('disabled','#888888')])
        style.configure('TLabelframe', borderwidth=1, relief='solid', bordercolor='#626262', lightcolor='#626262', darkcolor='#626262')
        style.configure('TProgressbar', background='#60a5e8', troughcolor=field)
        style.configure('TCheckbutton', indicatorbackground=field, indicatorforeground=fg)
        style.configure('TRadiobutton', indicatorbackground=field, indicatorforeground=fg)
        style.map('TCheckbutton', indicatorbackground=[('selected','#386a9e')])
        style.map('TRadiobutton', indicatorbackground=[('selected','#386a9e')])
    else:
        style.theme_use(_dialog_light_theme)
    for name, font in _dialog_fonts.items():
        style.configure(name, font=font)
    _dialog_theme_state = dark


def dark_control_metrics(widget, dark):
    """Scale clam's fixed-pixel control elements to the dialog font/DPI."""
    if not isinstance(widget, (ttk.Button, ttk.Checkbutton, ttk.Radiobutton)):
        return
    original = getattr(widget, '_dialog_base_style', None)
    if original is None:
        original = str(widget.cget('style'))
        widget._dialog_base_style = original
    if not dark:
        widget.configure(style=original)
        return
    style = ttk.Style(widget)
    kind = widget.winfo_class()
    base = original or kind
    font = style.lookup(base, 'font') or 'TkDefaultFont'
    try:
        pixels = tkfont.Font(root=widget, font=font).metrics('linespace')
    except tk.TclError:
        pixels = 16
    scale = max(1.0, pixels / 16.0)
    size = max(13, round(14 * scale))
    name = f'BSR{size}.{base}'
    if name not in _dialog_metric_styles:
        if kind == 'TButton':
            style.configure(name, padding=(round(5*scale), round(2*scale)), anchor='center', justify='center')
        else:
            element = f'BSR{size}.{kind}.indicator'
            if element not in _dialog_indicator_images:
                images = []
                for disabled, selected, active in ((False,False,False),(True,True,False),(True,False,False),(False,True,True),(False,True,False),(False,False,True)):
                    n = size*4
                    im = Image.new('RGBA',(n,n),(0,0,0,0))
                    draw = ImageDraw.Draw(im)
                    edge = '#666666' if disabled else ('#b0b0b0' if active else '#999999')
                    fill = '#303030' if not selected or disabled else '#386a9e'
                    bounds = (2,2,n-3,n-3)
                    if kind == 'TRadiobutton':
                        draw.ellipse(bounds,fill=fill,outline=edge,width=4)
                        if selected:
                            q = round(n*.30)
                            draw.ellipse((q,q,n-q,n-q),fill='#888888' if disabled else '#ffffff')
                    else:
                        draw.rectangle(bounds,fill=fill,outline=edge,width=max(4,round(n*.06)))
                        if selected:
                            draw.line([(round(n*.22),round(n*.51)),(round(n*.43),round(n*.72)),(round(n*.79),round(n*.28))],fill='#888888' if disabled else '#ffffff',width=max(5,round(n*.12)),joint='curve')
                    indicator = Image.new('RGBA', (size + round(2*scale), size), (0,0,0,0))
                    indicator.paste(im.resize((size,size),Image.Resampling.LANCZOS), (0,0))
                    images.append(ImageTk.PhotoImage(indicator,master=ui_root))
                style.element_create(element,'image',images[0],('disabled','selected',images[1]),('disabled',images[2]),('selected','active',images[3]),('selected',images[4]),('active',images[5]),sticky='w')
                _dialog_indicator_images[element] = images
            def replace_indicator(layout):
                result = []
                for item, opts in layout:
                    opts = dict(opts)
                    if 'children' in opts: opts['children'] = replace_indicator(opts['children'])
                    result.append((element if item.endswith('.indicator') else item,opts))
                return result
            style.layout(name,replace_indicator(style.layout(base)))
            style.configure(name,padding=(0,0))
        _dialog_metric_styles.add(name)
    widget.configure(style=name)


_slider_procs = {}


def dark_slider(hwnd, dark):
    # Keep the native trackbar's geometry, input handling and notifications.
    if hwnd not in _slider_procs:
        def proc(h, msg, wp, lp):
            old = _slider_procs[h][0]
            if msg == win32con.WM_NCDESTROY:
                _slider_procs.pop(h, None)
                return win32gui.CallWindowProc(old, h, msg, wp, lp)
            if msg == win32con.WM_ERASEBKGND:
                return 1
            if msg == win32con.WM_PAINT:
                dc, ps = win32gui.BeginPaint(h)
                try:
                    def fill(rect, color):
                        brush = win32gui.CreateSolidBrush(color)
                        try: win32gui.FillRect(dc, rect, brush)
                        finally: win32gui.DeleteObject(brush)
                    def rect(message):
                        r = wintypes.RECT()
                        win32gui.SendMessage(h, message, 0, ctypes.addressof(r))
                        return r.left, r.top, r.right, r.bottom
                    dark_mode = _slider_procs[h][1]
                    fill(win32gui.GetClientRect(h), 0x202020 if dark_mode else win32gui.GetSysColor(win32con.COLOR_BTNFACE))
                    l,t,r,b = rect(0x41a) # TBM_GETCHANNELRECT
                    a,c,d,e = rect(0x419) # TBM_GETTHUMBRECT
                    # Center the track on the actual client height. Native trackbars
                    # reserve space below for ticks, which dark painting omits.
                    _, client_top, _, client_bottom = win32gui.GetClientRect(h)
                    dy = (client_top + client_bottom - t - b) // 2
                    t, b = t + dy, b + dy
                    c, e = c + dy, e + dy
                    enabled = win32gui.IsWindowEnabled(h)
                    fill((l,t,r,b), (0x555555 if enabled else 0x383838) if dark_mode else win32gui.GetSysColor(win32con.COLOR_3DSHADOW if enabled else win32con.COLOR_3DLIGHT))
                    # Both themes omit tick marks and use identical centered geometry.
                    color = (0xd78b35 if enabled else 0x666666) if dark_mode else (0xd77800 if enabled else win32gui.GetSysColor(win32con.COLOR_GRAYTEXT))
                    tip = max(1,min((d-a)//2,(e-c)//3))
                    brush = win32gui.CreateSolidBrush(color)
                    pen = win32gui.CreatePen(0,1,color)
                    oldbrush = win32gui.SelectObject(dc,brush)
                    oldpen = win32gui.SelectObject(dc,pen)
                    try:
                        win32gui.Polygon(dc,[(a,c),(d-1,c),(d-1,e-tip),( (a+d)//2,e-1),(a,e-tip)])
                    finally:
                        win32gui.SelectObject(dc,oldpen); win32gui.SelectObject(dc,oldbrush)
                        win32gui.DeleteObject(pen); win32gui.DeleteObject(brush)
                    if win32gui.GetFocus() == h:
                        win32gui.DrawFocusRect(dc, (a,c,d,e))
                finally: win32gui.EndPaint(h, ps)
                return 0
            result = win32gui.CallWindowProc(old,h,msg,wp,lp)
            if h in _slider_procs and msg in (0x200,0x201,0x202,0x100,0x101,0x405,0xA,7,8,0x47):
                win32gui.InvalidateRect(h,None,False)
            return result
        old = win32gui.SetWindowLong(hwnd, win32con.GWL_WNDPROC, proc)
        _slider_procs[hwnd] = [old, dark, proc]
    if hwnd in _slider_procs:
        _slider_procs[hwnd][1] = dark
    win32gui.InvalidateRect(hwnd,None,True)


def match_dialog_metrics(win, dark):
    widgets = []
    def collect(w):
        if isinstance(w, tk.Toplevel) and w is not win: return
        if isinstance(w, ttk.Widget): widgets.append(w)
        for child in w.winfo_children(): collect(child)
    collect(win)
    style = ttk.Style(win)
    # Measure native light controls, including custom dialog fonts, rather than
    # guessing DPI-dependent padding. Restore the dark theme before painting.
    for w in widgets:
        if not hasattr(w, '_dialog_base_style'):
            w._dialog_base_style = str(w.cget('style'))
    if not dark:
        for w in widgets: w.configure(style=w._dialog_base_style)
        win.update_idletasks()
        for w in widgets: w._bsr_light_size = (w.winfo_reqwidth(),w.winfo_reqheight())
        return
    for w in widgets: w.configure(style=w._dialog_base_style)
    # Use a separate, withdrawn Tcl/Tk interpreter for native measurements.
    # Its theme never changes the theme of the visible application.
    targets = []
    probe = None
    try:
        probe = tk.Tk()
        probe.withdraw()
        probe.tk.call('tk', 'scaling', win.tk.call('tk', 'scaling'))
        native = ttk.Style(probe)
        native.theme_use(_dialog_light_theme)
        probe_fonts = []
        for w in widgets:
            if not isinstance(w, (ttk.Button, ttk.Checkbutton, ttk.Radiobutton,
                                  ttk.Label, ttk.Entry, ttk.Combobox, ttk.Spinbox)):
                continue
            try:
                base = w._dialog_base_style or w.winfo_class()
                font = (w.cget('font') if 'font' in w.keys() else '') or style.lookup(base, 'font') or 'TkDefaultFont'
                actual = tkfont.Font(root=w, font=font).actual()
                probe_font = tkfont.Font(root=probe, **actual)
                probe_fonts.append(probe_font)
                native.configure(base, font=probe_font)
                opts = {'style': base}
                for key in ('text', 'width', 'padding', 'compound', 'anchor', 'justify', 'wraplength'):
                    if key in w.keys():
                        val = w.cget(key)
                        if str(val) != '': opts[key] = val
                if 'textvariable' in w.keys() and str(w.cget('textvariable')):
                    if 'text' in w.keys(): opts['text'] = w.getvar(w.cget('textvariable'))
                clone = type(w)(probe, **opts)
                clone.state(w.state())
                probe.update_idletasks()
                targets.append((w, clone.winfo_reqwidth(), clone.winfo_reqheight()))
                if isinstance(w, ttk.Button):
                    w._bsr_native_button_width = native.lookup(base, 'width')
                clone.destroy()
            except (tk.TclError, ValueError, TypeError):
                if hasattr(w, '_bsr_light_size'): targets.append((w, *w._bsr_light_size))
    except (tk.TclError, ValueError):
        targets = [(w,*w._bsr_light_size) for w in widgets if hasattr(w,'_bsr_light_size')]
    finally:
        if probe is not None: probe.destroy()
    for w in widgets:
        if isinstance(w, ttk.Scrollbar):
            base = w._dialog_base_style or w.winfo_class()
            orient = 'Vertical' if str(w.cget('orient')) == 'vertical' else 'Horizontal'
            # ttk prepends the orientation to scrollbar style names. Register
            # the resulting full layout explicitly, using the active theme.
            name = 'BSRScroll'+str(w.winfo_id())+'.'+base
            try:
                hwnd = win32gui.GetAncestor(win.winfo_id(), win32con.GA_ROOT)
                dpi = ctypes.windll.user32.GetDpiForWindow(hwnd) or 96
                metric = 2 if str(w.cget('orient')) == 'vertical' else 3
                size = ctypes.windll.user32.GetSystemMetricsForDpi(metric,dpi)
            except Exception:
                size = win32api.GetSystemMetrics(2)
            try:
                oriented = orient + '.' + name
                style.layout(oriented, style.layout(orient + '.TScrollbar'))
                style.configure(oriented, arrowsize=max(12,size), width=max(12,size))
                w.configure(style=name)
            except tk.TclError:
                # Keep a usable standard scrollbar if a theme lacks a layout.
                w.configure(style='')
    for w in widgets:
        dark_control_metrics(w,True)
        if isinstance(w, ttk.Button) and hasattr(w, '_bsr_native_button_width'):
            style.configure(str(w.cget('style')), width=w._bsr_native_button_width or 0)
        if isinstance(w,(ttk.Combobox,ttk.Spinbox)):
            base = w._dialog_base_style or w.winfo_class()
            name = 'BSRArrow'+str(w.winfo_id())+'.'+base
            try:
                font = w.cget('font') or style.lookup(base,'font') or 'TkDefaultFont'
                pixels = tkfont.Font(root=w,font=font).metrics('linespace')
                style.configure(name, arrowsize=max(12,round(pixels*.65)))
                w.configure(style=name)
            except tk.TclError: pass
    win.update_idletasks()
    for w, width, height in targets:
        if isinstance(w,(ttk.Frame,ttk.Labelframe,ttk.Separator,ttk.Scrollbar)): continue
        base = str(w.cget('style')) or w.winfo_class()
        name = 'BSRMetric'+str(w.winfo_id())+'.'+base
        try:
            style.layout(name,style.layout(base))
            raw = style.lookup(base,'padding') or '0'
            vals = [w.winfo_pixels(str(x)) for x in w.tk.splitlist(raw)]
            if len(vals)==1: vals *= 4
            elif len(vals)==2: vals *= 2
            elif len(vals)==3: vals.append(vals[1])
            if len(vals)!=4: vals=[0]*4
            dx,dy=width-w.winfo_reqwidth(),height-w.winfo_reqheight()
            vals=[max(0,vals[0]+dx//2),max(0,vals[1]+dy//2),max(0,vals[2]+dx-dx//2),max(0,vals[3]+dy-dy//2)]
            if isinstance(w, (ttk.Checkbutton, ttk.Radiobutton)):
                vals[2] += vals[0]
                vals[0] = 0
            style.configure(name,padding=tuple(vals))
            if isinstance(w, ttk.Button):
                style.configure(name, anchor='center', justify='center')
            w.configure(style=name)
        except (tk.TclError,ValueError): pass


def theme_dialog(win):
    dark = dialog_dark()
    if _dialog_theme_state != dark:
        refresh_dialog_themes()
    configure_dialog_styles(dark)
    bg, fg = ('#202020','#eeeeee') if dark else ('SystemButtonFace','SystemWindowText')
    field = '#303030' if dark else 'SystemWindow'
    disabled = '#888888' if dark else 'SystemGrayText'
    def visit(widget):
        if isinstance(widget, tk.Toplevel) and widget is not win:
            return
        if isinstance(widget, ttk.Widget):
            pass  # ttk metrics are matched after visiting the dialog
        else:
            opts = widget.keys()
            original = getattr(widget, '_dialog_original_colors', None)
            if original is None:
                original = {k: widget.cget(k) for k in ('background','foreground','activebackground','activeforeground','disabledforeground','highlightbackground','highlightcolor','insertbackground','selectbackground','selectforeground','selectcolor') if k in opts}
                widget._dialog_original_colors = original
            changes = {}
            for k, old in original.items():
                # Explicit artwork colors (swatches, black preview, tooltip) are not UI chrome.
                if str(old).startswith('#') and str(old).lower() not in ('#d9d9d9','#f0f0f0','#ffffff','#000000') and k in ('background','activebackground','foreground','highlightbackground','highlightcolor'):
                    if k == 'foreground' and old == '#0066cc': changes[k] = '#75baff' if dark else old
                    continue
                if not dark: changes[k] = old; continue
                changes[k] = {'background':field if isinstance(widget,(tk.Entry,tk.Text,tk.Button)) else bg,
                    'foreground':disabled if str(old).lower() == 'systemgraytext' else fg,
                    'activebackground':'#404040','activeforeground':fg,'disabledforeground':disabled,
                    'highlightbackground':bg,'highlightcolor':'#707070','insertbackground':fg,
                    'selectbackground':'#385d86','selectforeground':'#ffffff','selectcolor':field}[k]
            if isinstance(widget, tk.Canvas) and str(original.get('background','')).lower() in ('black','#000000'):
                changes.pop('background', None)
            if isinstance(widget, (tk.Button,tk.Frame)) and str(original.get('background','')).startswith('#') and str(original.get('background','')).lower() not in ('#d9d9d9','#f0f0f0'):
                changes.pop('background',None); changes.pop('activebackground',None)
            if changes: widget.configure(**changes)
        for child in widget.winfo_children(): visit(child)
    visit(win)
    if getattr(win, "_bsr_metrics_dark", None) != dark:
        match_dialog_metrics(win, dark)
        win._bsr_metrics_dark = dark
        # Canvas-hosted dialogs must recalculate their viewport after ttk changes.
        reflow = getattr(win, '_bsr_theme_reflow', None)
        if reflow is not None:
            win.update_idletasks()
            reflow()
            win.update_idletasks()
    try:
        hwnd = win32gui.GetAncestor(win.winfo_id(), win32con.GA_ROOT)
        value = ctypes.c_int(int(dark))
        dwm = ctypes.windll.dwmapi.DwmSetWindowAttribute
        dwm.argtypes = [wintypes.HWND, wintypes.DWORD, ctypes.c_void_p, wintypes.DWORD]
        dwm.restype = ctypes.c_long
        if dwm(hwnd, 20, ctypes.byref(value), ctypes.sizeof(value)) != 0:
            dwm(hwnd, 19, ctypes.byref(value), ctypes.sizeof(value))
        # Force Windows to repaint the non-client frame without activation.
        win32gui.SetWindowPos(hwnd, 0, 0, 0, 0, 0,
            win32con.SWP_NOMOVE | win32con.SWP_NOSIZE | win32con.SWP_NOZORDER |
            win32con.SWP_NOACTIVATE | win32con.SWP_FRAMECHANGED)
        # DWM may cache the caption until WM_NCACTIVATE, especially for
        # inactive windows. Refresh its visual state without activating it.
        def repaint_caption():
            if not win32gui.IsWindow(hwnd):
                return
            active = int(win32gui.GetForegroundWindow() == hwnd)
            win32gui.SendMessage(hwnd, win32con.WM_NCACTIVATE, 1 - active, 0)
            win32gui.SendMessage(hwnd, win32con.WM_NCACTIVATE, active, 0)
            win32gui.RedrawWindow(hwnd, None, None,
                0x0400 | 0x0100 | 0x0001)  # FRAME | UPDATENOW | INVALIDATE
        repaint_caption()
        # Repeat after Tk and DWM have processed the theme/layout changes.
        def repaint_caption_later():
            try:
                if win.winfo_exists() and win32gui.GetAncestor(win.winfo_id(), win32con.GA_ROOT) == hwnd:
                    repaint_caption()
            except Exception:
                pass
        win.after_idle(repaint_caption_later)
        def native_child(child, _):
            if win32gui.GetClassName(child).lower() == 'msctls_trackbar32':
                apply_menu_theme(child)
                fn = ctypes.windll.uxtheme.SetWindowTheme
                fn.argtypes = [wintypes.HWND, wintypes.LPCWSTR, wintypes.LPCWSTR]
                fn(child, None, None)
                dark_slider(child, dark)
            return True
        win32gui.EnumChildWindows(hwnd, native_child, None)
    except Exception:
        pass


def refresh_dialog_themes():
    if ui_root is None: return
    dark = dialog_dark()
    if _dialog_theme_state == dark: return
    def dialogs(parent):
        for win in parent.winfo_children():
            if isinstance(win, tk.Toplevel) and not win.overrideredirect() and win not in outline_windows and win not in dim_windows:
                yield win
            yield from dialogs(win)
    windows = list(dialogs(ui_root))
    if _dialog_theme_state is False:
        for win in windows: match_dialog_metrics(win, False)
    configure_dialog_styles(dark)
    for win in windows:
        if win.winfo_exists(): theme_dialog(win)


def poll_application_theme():
    apply_menu_theme()
    refresh_dialog_themes()
    ui_root.after(1000, poll_application_theme)


def validate_storage_paths():
    changed = False
    for key in ('destination', 'scratch'):
        if not os.path.isdir(additional[key]):
            default = ADDITIONAL_DEFAULTS[key]
            if additional[key] != default:
                additional[key] = default
                changed = True
    if changed:
        save_additional()
    return changed


def is_fat32_volume(path):
    # Resolve the actual volume, including mounted folders and UNC shares.
    try:
        path = os.path.abspath(path)
        while not os.path.exists(path):
            parent = os.path.dirname(path)
            if parent == path:
                break
            path = parent
        root = ctypes.create_unicode_buffer(32768)
        if not ctypes.windll.kernel32.GetVolumePathNameW(path, root, len(root)):
            return False
        return win32api.GetVolumeInformation(root.value)[4].upper() == 'FAT32'
    except Exception:
        return False


def requires_fat32_split(options):
    destination = options['destination'] if options['auto'] else prompt_save_folder(options)
    return is_fat32_volume(options['scratch']) or is_fat32_volume(destination)


# Shared defaults for the media dialogs and the FFmpeg installation prompt.
MEDIA_DEFAULT_KEYS = {
    "Video": ("fps", "source", "video", "vfw", "container", "crf", "preset", "intermediate"),
    "Audio": ("audio", "bitrate", "sample_rate", "channels", "device", "playback_volume", "recording_device", "recording_volume"),
}


def ffmpeg_media_defaults(kind):
    return {key: MEDIA_DEFAULTS[key] for key in MEDIA_DEFAULT_KEYS[kind]}


def offer_ffmpeg_defaults(parent):
    if not messagebox.askyesno("FFmpeg", "Would you like to restore the default video and audio settings to use FFmpeg?\n\nThis will replace your current video and audio settings.", parent=parent):
        return
    # Existing dialogs may have been constructed without FFmpeg encoders.
    # Close them before resetting so stale controls cannot overwrite defaults.
    for kind in ("Video", "Audio"):
        existing = media_windows.get(kind)
        if existing is not None and existing.winfo_exists():
            existing.destroy()
        media_settings.update(ffmpeg_media_defaults(kind))
    media_settings.update(avi_fallback=False, skip_ffmpeg_prompt=False)
    save_media()


def open_additional_settings():
    global additional_window
    validate_storage_paths()
    if additional_window is not None and additional_window.winfo_exists():
        raise_dialog(additional_window); return
    win = additional_window = tk.Toplevel(ui_root)
    win.withdraw(); win.title("Advanced settings"); win.resizable(False, False)
    x,y = win32gui.GetCursorPos()
    def px(n): return scaled_indicator_diameter(n,x,y)
    panel = ttk.Frame(win, padding=px(14)); panel.pack(fill="both", expand=True)
    auto = tk.BooleanVar(value=additional['auto'])
    fat = tk.BooleanVar(value=additional['fat32'])
    dest = tk.StringVar(value=additional['destination'])
    scratch = tk.StringVar(value=additional['scratch'])
    def save(*args):
        additional.update(auto=auto.get(), fat32=fat.get(), destination=dest.get(), scratch=scratch.get())
        save_additional()
        state = 'normal' if auto.get() else 'disabled'
        dest_label.configure(state=state); dest_button.configure(state=state); dest_open.configure(state=state)
        if requires_fat32_split(additional):
            fat_checkbox.grid_remove()
        else:
            fat_checkbox.grid()
    def browse(var):
        path = filedialog.askdirectory(parent=win, initialdir=var.get() if os.path.isdir(var.get()) else os.path.expanduser('~'))
        if path: var.set(os.path.normpath(path))
    def open_folder(var, key):
        try:
            if not os.path.isdir(var.get()):
                var.set(ADDITIONAL_DEFAULTS[key])
            os.makedirs(var.get(), exist_ok=True)
            os.startfile(var.get())
        except OSError as e:
            messagebox.showerror("Open folder", str(e), parent=win)
    ttk.Radiobutton(panel,text="Prompt to save",variable=auto,value=False).grid(row=0,column=0,sticky='w')
    ttk.Radiobutton(panel,text="Auto save to",variable=auto,value=True).grid(row=1,column=0,sticky='w')
    dest_label=ttk.Label(panel,textvariable=dest,wraplength=px(350)); dest_label.grid(row=1,column=1,sticky='w',padx=px(8))
    dest_button=ttk.Button(panel,text="Browse...",command=lambda:browse(dest)); dest_button.grid(row=1,column=2)
    dest_open = ttk.Button(panel,text="Open folder",command=lambda:open_folder(dest, "destination")); dest_open.grid(row=1,column=3,padx=(px(5),0))
    fat_checkbox = ttk.Checkbutton(panel,text="Divide recordings to 4GB file each",variable=fat)
    fat_checkbox.grid(row=2,column=0,columnspan=4,sticky='w',pady=px(12))
    ttk.Label(panel,text="Scratch disk path").grid(row=3,column=0,sticky='w')
    ttk.Label(panel,textvariable=scratch,wraplength=px(350)).grid(row=3,column=1,sticky='w',padx=px(8))
    ttk.Button(panel,text="Browse...",command=lambda:browse(scratch)).grid(row=3,column=2)
    ttk.Button(panel,text="Open folder",command=lambda:open_folder(scratch, "scratch")).grid(row=3,column=3,padx=(px(5),0))
    theme = tk.StringVar(value=additional['theme'] if additional['theme'] in ('Follow Windows', 'Light', 'Dark') else 'Follow Windows')
    ttk.Label(panel, text="Application theme").grid(row=4,column=0,sticky='w',pady=(px(12),0))
    theme_choice = ttk.Combobox(panel, textvariable=theme, values=('Follow Windows', 'Light', 'Dark'), state='readonly', width=18)
    theme_choice.grid(row=4,column=1,columnspan=3,sticky='w',padx=px(8),pady=(px(12),0))
    def change_theme(*args):
        additional['theme'] = theme.get()
        save_additional()
        apply_menu_theme()
        refresh_dialog_themes()
    theme.trace_add('write', change_theme)
    def restore():
        auto.set(False); fat.set(False); dest.set(ADDITIONAL_DEFAULTS['destination']); scratch.set(ADDITIONAL_DEFAULTS['scratch'])
        theme.set(ADDITIONAL_DEFAULTS['theme'])
    def refresh_ffmpeg_button():
        available = bool(shutil.which("ffmpeg") or refresh_ffmpeg_path())
        ffmpeg_button.configure(text="Update FFmpeg" if available else "Install FFmpeg", state="normal")
    def manage_ffmpeg():
        updating = bool(shutil.which("ffmpeg") or refresh_ffmpeg_path())
        action = "upgrade" if updating else "install"
        # Capture the same output displayed in PowerShell for failure details.
        fd, log_path = tempfile.mkstemp(prefix="BrilliantScreenRecorder_winget_", suffix=".log")
        os.close(fd)
        quoted_path = "'" + log_path.replace("'", "''") + "'"
        command = (
            f"if (-not (Get-Command winget -ErrorAction SilentlyContinue)) {{ "
            f"'WinGet is not installed or could not be found.' | Tee-Object -FilePath {quoted_path}; exit 1 }}; "
            f"winget {action} -e --id Gyan.FFmpeg 2>&1 | Tee-Object -FilePath {quoted_path}; exit $LASTEXITCODE"
        )
        try:
            proc = subprocess.Popen(["powershell.exe", "-NoProfile", "-Command", command],
                                    creationflags=subprocess.CREATE_NEW_CONSOLE)
        except OSError as e:
            try: os.remove(log_path)
            except OSError: pass
            messagebox.showerror("FFmpeg", str(e), parent=win); return
        ffmpeg_button.configure(state="disabled")
        win.attributes("-topmost", False)
        def poll():
            code = proc.poll()
            if code is None:
                ui_root.after(250, poll); return
            details = ""
            try:
                with open(log_path, "rb") as f: raw = f.read()
                details = raw.decode("utf-16" if raw.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig", errors="replace")
            except OSError: pass
            finally:
                try: os.remove(log_path)
                except OSError: pass
            available = refresh_ffmpeg_path()
            if available and not updating:
                media_settings.update(skip_ffmpeg_prompt=False)
                save_media()
            parent = win if win.winfo_exists() else ui_root
            if win.winfo_exists():
                refresh_ffmpeg_button(); raise_dialog(win)
            if updating and (code & 0xffffffff) == 0x8A15002B:
                messagebox.showinfo("FFmpeg", "No FFmpeg updates were found.", parent=parent)
                if available:
                    offer_ffmpeg_defaults(parent)
            elif code == 0 and available:
                messagebox.showinfo("FFmpeg", "FFmpeg has been successfully updated." if updating else "FFmpeg is now installed.", parent=parent)
                offer_ffmpeg_defaults(parent)
            else:
                import re
                details = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", details)
                lines = [line.strip() for line in details.splitlines() if line.strip() and not re.fullmatch(r"[-\\|/\s]+", line)]
                reason = "\n".join(lines[-12:])[-1800:]
                if code == 0 and not available:
                    reason = "WinGet completed successfully, but FFmpeg could not be found on PATH. Try restarting Brilliant Screen Recorder."
                elif not reason:
                    reason = "WinGet did not provide an error description."
                messagebox.showerror("FFmpeg", f"FFmpeg could not be {'updated' if updating else 'installed'}.\n\n{reason}\n\nExit code: 0x{code & 0xffffffff:08X}", parent=parent)
        ui_root.after(250, poll)
    footer=ttk.Frame(panel); footer.grid(row=5,column=0,columnspan=4,sticky='ew',pady=(px(16),0))
    ffmpeg_button = ttk.Button(footer, command=manage_ffmpeg)
    ffmpeg_button.pack(side='left',padx=(0,px(10)))
    refresh_ffmpeg_button()
    ttk.Button(footer,text="Close",command=win.destroy).pack(side='right')
    ttk.Button(footer,text="Restore defaults",command=restore).pack(side='right',padx=px(5))
    for var in (auto,fat,dest,scratch): var.trace_add('write',save)
    save(); bind_dialog_keys(win,win.destroy); center_dialog(win); raise_dialog(win)


def disk_space_ok(options, total):
    def existing(path):
        path = os.path.abspath(path)
        while not os.path.exists(path):
            parent = os.path.dirname(path)
            if parent == path: raise OSError('Storage path unavailable: ' + path)
            path = parent
        return path
    if shutil.disk_usage(options['scratch']).free < max(128*1024**2, total*2 + 64*1024**2): return False
    if options['auto'] and shutil.disk_usage(existing(options['destination'])).free < max(128*1024**2, total + 64*1024**2): return False
    return True


def next_capture(folder, extension):
    n=1
    while os.path.exists(os.path.join(folder, f"Capture{n}.{extension}")): n+=1
    return os.path.join(folder, f"Capture{n}.{extension}")


ffmpeg_dialog = None


def refresh_ffmpeg_path():
    # The running process does not inherit PATH changes made by installers.
    import winreg
    paths = [os.environ.get("PATH", "")]
    for root, key in ((winreg.HKEY_LOCAL_MACHINE, r"SYSTEM\CurrentControlSet\Control\Session Manager\Environment"),
                      (winreg.HKEY_CURRENT_USER, "Environment")):
        try:
            with winreg.OpenKey(root, key) as handle:
                paths.append(os.path.expandvars(winreg.QueryValueEx(handle, "Path")[0]))
        except OSError:
            pass
    os.environ["PATH"] = os.pathsep.join(dict.fromkeys(os.pathsep.join(paths).split(os.pathsep)))
    return shutil.which("ffmpeg") is not None


def default_avi_codec():
    codecs = windows_codecs()
    return next((name for name, tag in codecs.items() if tag.lower() == "msvc"), next(iter(codecs), ""))


def use_avi_defaults():
    if not media_settings['avi_fallback']:
        media_settings.update(source="Installed Windows codecs", vfw=default_avi_codec(),
                              container="avi", intermediate="Direct encoding", audio="pcm_s16le", avi_fallback=True)
        save_media()


def require_ffmpeg():
    global ffmpeg_dialog
    if shutil.which("ffmpeg") or refresh_ffmpeg_path():
        return True
    if media_settings['skip_ffmpeg_prompt']:
        use_avi_defaults(); return False
    if ffmpeg_dialog is not None and ffmpeg_dialog.winfo_exists():
        raise_dialog(ffmpeg_dialog); return False
    win = ffmpeg_dialog = tk.Toplevel(ui_root)
    win.withdraw(); win.title("FFmpeg not found"); win.resizable(False, False)
    x, y = win32gui.GetCursorPos()
    def px(n): return scaled_indicator_diameter(n, x, y)
    font = ("Segoe UI", -px(13))
    label = tk.Label(win, font=font, justify="left", wraplength=px(460), text=(
        "Brilliant Screen Recorder is designed to use FFmpeg at default, but it was not found on this system. "
        "Would you like to install it or to use a default Windows AVI codec instead?"))
    label.pack(padx=px(20), pady=px(18))
    skip = tk.BooleanVar(win, value=False)
    tk.Checkbutton(win, text="Do not show again", variable=skip, font=font).pack(pady=(0,px(10)))
    footer = tk.Frame(win); footer.pack(pady=(0, px(16)))
    def close():
        use_avi_defaults()
        suppress = skip.get()
        media_settings['skip_ffmpeg_prompt'] = suppress; save_media()
        win.destroy()
        if suppress:
            messagebox.showinfo("FFmpeg", "You can always install/update FFmpeg from the Advanced settings section.", parent=ui_root)
    def install():
        try:
            proc = subprocess.Popen(["powershell.exe", "-NoProfile", "-Command",
                "winget install -e --id Gyan.FFmpeg; exit $LASTEXITCODE"], creationflags=subprocess.CREATE_NEW_CONSOLE)
        except OSError as e:
            messagebox.showerror("FFmpeg installation", str(e), parent=win); return
        install_button.configure(state="disabled"); avi_button.configure(state="disabled")
        win.attributes("-topmost", False)
        def poll():
            code = proc.poll()
            if code is None:
                ui_root.after(250, poll); return
            available = refresh_ffmpeg_path()
            if not win.winfo_exists(): return
            if available and code == 0:
                media_settings['skip_ffmpeg_prompt'] = False
                save_media()
                raise_dialog(win)
                messagebox.showinfo("FFmpeg", "FFmpeg is now installed.", parent=win)
                offer_ffmpeg_defaults(win)
                win.destroy()
            else:
                label.configure(text=f"FFmpeg could not be located after installation (exit code {code}). Please try again or use AVI.")
                install_button.configure(state="normal"); avi_button.configure(state="normal")
                center_dialog(win); raise_dialog(win)
        ui_root.after(250, poll)
    install_button = tk.Button(footer, text="Install FFmpeg", font=font, command=install)
    install_button.pack(side="left", padx=px(5))
    avi_button = tk.Button(footer, text="Use AVI", font=font, command=close)
    avi_button.pack(side="left", padx=px(5))
    def dismiss():
        if str(avi_button['state']) != 'disabled': close()
    win.protocol('WM_DELETE_WINDOW', dismiss)
    bind_dialog_keys(win, dismiss); center_dialog(win); raise_dialog(win)
    ui_root.wait_window(win)
    return bool(shutil.which("ffmpeg"))


def ffmpeg_encoders(kind):
    result = subprocess.run(["ffmpeg", "-hide_banner", "-encoders"],
                            capture_output=True, text=True, check=True,
                            creationflags=subprocess.CREATE_NO_WINDOW)
    return sorted({parts[1] for line in result.stdout.splitlines()
                   if len(parts := line.split()) >= 2 and len(parts[0]) == 6
                   and parts[0][0] == kind and parts[1] != "="})


# Native Video for Windows compression (same bitness as this process).
class ICINFO(ctypes.Structure):
    _fields_ = [(k, wintypes.DWORD) for k in ("dwSize", "fccType", "fccHandler", "dwFlags", "dwVersion", "dwVersionICM")] + [("szName", ctypes.c_wchar * 16), ("szDescription", ctypes.c_wchar * 128), ("szDriver", ctypes.c_wchar * 128)]


def fcc(value):
    return int.from_bytes(value.encode("latin1"), "little")


def windows_codecs():
    import winreg
    dll = ctypes.WinDLL("msvfw32")
    dll.ICInfo.argtypes = [wintypes.DWORD, wintypes.DWORD, ctypes.POINTER(ICINFO)]
    dll.ICInfo.restype = wintypes.BOOL
    dll.ICOpen.argtypes = [wintypes.DWORD, wintypes.DWORD, wintypes.UINT]
    dll.ICOpen.restype = ctypes.c_void_p
    dll.ICGetInfo.argtypes = [ctypes.c_void_p, ctypes.POINTER(ICINFO), wintypes.DWORD]
    dll.ICGetInfo.restype = wintypes.DWORD
    dll.ICClose.argtypes = [ctypes.c_void_p]
    dll.ICClose.restype = wintypes.LONG
    tags = {}
    for i in range(4096):
        info = ICINFO(); info.dwSize = ctypes.sizeof(info)
        if not dll.ICInfo(fcc("vidc"), i, ctypes.byref(info)): break
        tag = info.fccHandler.to_bytes(4, "little").decode("latin1")
        tags[tag.lower()] = (tag, info.szDescription or info.szName)
    try:
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Windows NT\CurrentVersion\Drivers32") as key:
            for i in range(winreg.QueryInfoKey(key)[1]):
                name, driver, _ = winreg.EnumValue(key, i)
                if name.lower().startswith("vidc.") and len(name) == 9:
                    tag = name[5:]
                    old = tags.get(tag.lower(), (tag, ""))
                    tags[tag.lower()] = (old[0], old[1] or str(driver))
    except OSError:
        pass
    known = {"lags":"Lagarith Lossless Codec", "i420":"Intel IYUV codec", "iyuv":"Intel IYUV codec", "msvc":"Microsoft Video 1", "mrle":"Microsoft RLE", "tscc":"TechSmith Screen Capture Codec", "tsc2":"TechSmith Screen Codec 2", "cvid":"Cinepak Codec by Radius", "iv50":"Indeo video 5.06"}
    codecs = {}
    for tag, fallback in tags.values():
        hic = None
        try:
            hic = dll.ICOpen(fcc("vidc"), fcc(tag), 1)
            if not hic: continue
            info = ICINFO(); info.dwSize = ctypes.sizeof(info)
            result = dll.ICGetInfo(hic, ctypes.byref(info), ctypes.sizeof(info))
            name = (info.szDescription or info.szName) if result else ""
            name = name or known.get(tag.lower()) or fallback or "Windows video codec"
            codecs[f"{name} ({tag.upper()})"] = tag
        except OSError:
            continue
        finally:
            if hic: dll.ICClose(hic)
    return dict(sorted(codecs.items(), key=lambda item: item[0].lower()))


def configure_vfw(parent, tag):
    dll = ctypes.WinDLL("msvfw32")
    dll.ICOpen.argtypes = [wintypes.DWORD, wintypes.DWORD, wintypes.UINT]
    dll.ICOpen.restype = ctypes.c_void_p
    dll.ICSendMessage.argtypes = [ctypes.c_void_p, wintypes.UINT, ctypes.c_size_t, ctypes.c_size_t]
    dll.ICSendMessage.restype = ctypes.c_ssize_t
    dll.ICClose.argtypes = [ctypes.c_void_p]
    hic = dll.ICOpen(fcc("vidc"), fcc(tag), 1)
    if not hic: raise RuntimeError("Cannot open codec in compression mode.")
    try:
        if dll.ICSendMessage(hic, 0x5000 + 10, ctypes.c_size_t(-1).value, 0) != 0:
            raise RuntimeError("This codec does not provide a configuration dialog.")
        dll.ICSendMessage(hic, 0x5000 + 10, win32gui.GetAncestor(parent.winfo_id(), win32con.GA_ROOT), 0)
    finally:
        dll.ICClose(hic)


class AVIStreamInfo(ctypes.Structure):
    _fields_ = [(k, wintypes.DWORD) for k in ("fccType", "fccHandler", "dwFlags", "dwCaps")] + [("wPriority", wintypes.WORD), ("wLanguage", wintypes.WORD)] + [(k, wintypes.DWORD) for k in ("dwScale", "dwRate", "dwStart", "dwLength", "dwInitialFrames", "dwSuggestedBufferSize", "dwQuality", "dwSampleSize")] + [("rcFrame", wintypes.RECT), ("dwEditCount", wintypes.DWORD), ("dwFormatChangeCount", wintypes.DWORD), ("szName", ctypes.c_wchar * 64)]


class AVICompressOptions(ctypes.Structure):
    _fields_ = [(k, wintypes.DWORD) for k in ("fccType", "fccHandler", "dwKeyFrameEvery", "dwQuality", "dwBytesPerSecond", "dwFlags")] + [("lpFormat", ctypes.c_void_p), ("cbFormat", wintypes.DWORD), ("lpParms", ctypes.c_void_p), ("cbParms", wintypes.DWORD), ("dwInterleaveEvery", wintypes.DWORD)]


class BitmapInfoHeader(ctypes.Structure):
    _fields_ = [("biSize", wintypes.DWORD), ("biWidth", wintypes.LONG), ("biHeight", wintypes.LONG), ("biPlanes", wintypes.WORD), ("biBitCount", wintypes.WORD), ("biCompression", wintypes.DWORD), ("biSizeImage", wintypes.DWORD), ("biXPelsPerMeter", wintypes.LONG), ("biYPelsPerMeter", wintypes.LONG), ("biClrUsed", wintypes.DWORD), ("biClrImportant", wintypes.DWORD)]


def encode_vfw(source, output, tag, fps, duration):
    dll = ctypes.WinDLL("avifil32")
    P = ctypes.c_void_p; L = wintypes.LONG; D = wintypes.DWORD
    signatures = {"AVIFileOpenW": [ctypes.POINTER(P), wintypes.LPCWSTR, wintypes.UINT, P], "AVIFileCreateStreamW": [P, ctypes.POINTER(P), ctypes.POINTER(AVIStreamInfo)], "AVIMakeCompressedStream": [ctypes.POINTER(P), P, ctypes.POINTER(AVICompressOptions), P], "AVIStreamSetFormat": [P,L,P,L], "AVIStreamWrite": [P,L,L,P,L,D,P,P], "AVIStreamRelease": [P], "AVIFileRelease": [P]}
    for name, args in signatures.items():
        fn = getattr(dll,name); fn.argtypes = args; fn.restype = L
    def check(code, operation):
        if code != 0: raise RuntimeError(f"{operation}: AVI error 0x{code & 0xffffffff:08X}")
    cap = cv2.VideoCapture(source)
    file, raw, compressed = P(), P(), P()
    dll.AVIFileInit()
    try:
        ok, frame = cap.read()
        if not ok: raise RuntimeError("Cannot read intermediate recording.")
        h,w = frame.shape[:2]; bpp = 4 if tag.lower() == "lags" else 3; stride = (w*bpp+3)&~3
        check(dll.AVIFileOpenW(ctypes.byref(file), output, 0x1001, None), "AVIFileOpen")
        info = AVIStreamInfo(); info.fccType = fcc("vids"); info.dwScale = 1; info.dwRate = fps; info.dwQuality = 0xffffffff; info.rcFrame.right = w; info.rcFrame.bottom = h; info.dwSuggestedBufferSize = stride*h
        check(dll.AVIFileCreateStreamW(file, ctypes.byref(raw), ctypes.byref(info)), "AVIFileCreateStream")
        opts = AVICompressOptions(); opts.fccType = fcc("vids"); opts.fccHandler = fcc("LAGS" if tag.lower() == "lags" else tag); opts.dwQuality = 0xffffffff
        check(dll.AVIMakeCompressedStream(ctypes.byref(compressed), raw, ctypes.byref(opts), None), "AVIMakeCompressedStream")
        bmi = BitmapInfoHeader(); bmi.biSize = ctypes.sizeof(bmi); bmi.biWidth = w; bmi.biHeight = h; bmi.biPlanes = 1; bmi.biBitCount = bpp * 8; bmi.biSizeImage = stride*h
        check(dll.AVIStreamSetFormat(compressed, 0, ctypes.byref(bmi), ctypes.sizeof(bmi)), "AVIStreamSetFormat")
        i = 0
        while ok:
            check_cancel()
            report_progress(min(69, 70*i/max(1,duration*fps)))
            pixels = cv2.cvtColor(frame, cv2.COLOR_BGR2BGRA) if bpp == 4 else frame
            buf = np.zeros((h,stride), dtype=np.uint8); buf[:,:w*bpp] = pixels[::-1].reshape(h,w*bpp)
            check(dll.AVIStreamWrite(compressed,i,1,buf.ctypes.data,buf.nbytes,0x10 if tag.lower() == "lags" else 0,None,None), "AVIStreamWrite")
            i += 1; ok,frame = cap.read()
    finally:
        cap.release()
        if compressed: dll.AVIStreamRelease(compressed)
        if raw: dll.AVIStreamRelease(raw)
        if file: dll.AVIFileRelease(file)
        dll.AVIFileExit()


class DirectVFWWriter:
    def __init__(self, output, tag, fps, w, h):
        dll = ctypes.WinDLL("avifil32")
        P = ctypes.c_void_p; L = wintypes.LONG; D = wintypes.DWORD
        signatures = {"AVIFileOpenW": [ctypes.POINTER(P), wintypes.LPCWSTR, wintypes.UINT, P], "AVIFileCreateStreamW": [P, ctypes.POINTER(P), ctypes.POINTER(AVIStreamInfo)], "AVIMakeCompressedStream": [ctypes.POINTER(P), P, ctypes.POINTER(AVICompressOptions), P], "AVIStreamSetFormat": [P,L,P,L], "AVIStreamWrite": [P,L,L,P,L,D,P,P], "AVIStreamRelease": [P], "AVIFileRelease": [P]}
        for name, args in signatures.items():
            fn = getattr(dll,name); fn.argtypes = args; fn.restype = L
        def check(code, operation):
            if code != 0: raise RuntimeError(f"{operation}: AVI error 0x{code & 0xffffffff:08X}")
        file, raw, compressed = P(), P(), P()
        self.dll, self.file, self.raw, self.compressed = dll, file, raw, compressed
        self.check = check
        self.i = 0
        self.pcm_stream = P()
        self.keyframe = 0x10 if tag.lower() == "lags" else 0
        dll.AVIFileInit()
        try:
            bpp = 4 if tag.lower() == "lags" else 3; stride = (w*bpp+3)&~3
            check(dll.AVIFileOpenW(ctypes.byref(file), output, 0x1001, None), "AVIFileOpen")
            info = AVIStreamInfo(); info.fccType = fcc("vids"); info.dwScale = 1; info.dwRate = fps; info.dwQuality = 0xffffffff; info.rcFrame.right = w; info.rcFrame.bottom = h; info.dwSuggestedBufferSize = stride*h
            check(dll.AVIFileCreateStreamW(file, ctypes.byref(raw), ctypes.byref(info)), "AVIFileCreateStream")
            opts = AVICompressOptions(); opts.fccType = fcc("vids"); opts.fccHandler = fcc("LAGS" if tag.lower() == "lags" else tag); opts.dwQuality = 0xffffffff
            check(dll.AVIMakeCompressedStream(ctypes.byref(compressed), raw, ctypes.byref(opts), None), "AVIMakeCompressedStream")
            bmi = BitmapInfoHeader(); bmi.biSize = ctypes.sizeof(bmi); bmi.biWidth = w; bmi.biHeight = h; bmi.biPlanes = 1; bmi.biBitCount = bpp * 8; bmi.biSizeImage = stride*h
            check(dll.AVIStreamSetFormat(compressed, 0, ctypes.byref(bmi), ctypes.sizeof(bmi)), "AVIStreamSetFormat")
            self.w, self.h, self.bpp, self.stride = w,h,bpp,stride
        except BaseException:
            self.release()
            raise
    def isOpened(self): return bool(self.compressed)
    def write(self, frame):
        w,h,bpp,stride = self.w,self.h,self.bpp,self.stride
        pixels = cv2.cvtColor(frame, cv2.COLOR_BGR2BGRA) if bpp == 4 else frame
        buf = np.zeros((h,stride), dtype=np.uint8)
        buf[:,:w*bpp] = pixels[::-1].reshape(h,w*bpp)
        self.check(self.dll.AVIStreamWrite(self.compressed,self.i,1,buf.ctypes.data,buf.nbytes,self.keyframe,None,None), "AVIStreamWrite")
        self.i += 1
    def prepare_pcm(self, rate, channels):
        import struct
        block = channels * 2
        info = AVIStreamInfo()
        info.fccType = fcc("auds"); info.dwScale = block
        info.dwRate = rate * block; info.dwSampleSize = block
        info.dwQuality = 0xffffffff; info.dwSuggestedBufferSize = rate * block
        self.check(self.dll.AVIFileCreateStreamW(self.file, ctypes.byref(self.pcm_stream), ctypes.byref(info)), "Create native PCM stream")
        fmt = ctypes.create_string_buffer(struct.pack('<HHIIHHH', 1, channels, rate, rate*block, block, 16, 0))
        self.check(self.dll.AVIStreamSetFormat(self.pcm_stream, 0, fmt, 18), "Set native PCM format")
    def release(self):
        if self.pcm_stream: self.dll.AVIStreamRelease(self.pcm_stream)
        if self.compressed: self.dll.AVIStreamRelease(self.compressed)
        if self.raw: self.dll.AVIStreamRelease(self.raw)
        if self.file: self.dll.AVIFileRelease(self.file)
        self.dll.AVIFileExit()

class DirectFFmpegWriter:
    def __init__(self, output, cfg, w, h, logpath):
        cmd = ["ffmpeg", "-y", "-f", "rawvideo", "-pix_fmt", "bgr24", "-video_size", f"{w}x{h}", "-framerate", str(cfg["fps"]), "-i", "pipe:0", "-an", "-c:v", cfg["video"]]
        if cfg["video"] in ("libx264", "libx265"):
            cmd += ["-preset", cfg["preset"], "-crf", str(cfg["crf"]), "-pix_fmt", "yuv420p"]
        self.logpath = logpath
        self.log = open(logpath, "wb")
        try:
            self.proc = subprocess.Popen(cmd + [output], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=self.log, creationflags=0x08000000)
        except BaseException:
            self.log.close(); raise
    def isOpened(self): return self.proc.poll() is None
    def write(self, frame): self.proc.stdin.write(np.ascontiguousarray(frame).tobytes())
    def release(self):
        try:
            if processing_cancel.is_set(): self.proc.terminate()
            try: self.proc.stdin.close()
            except OSError: pass
            while self.proc.poll() is None:
                if processing_cancel.wait(.1): self.proc.terminate(); break
            code = self.proc.wait()
        finally: self.log.close()
        if code and not processing_cancel.is_set():
            raise RuntimeError(open(self.logpath, encoding="utf-8", errors="replace").read()[-2000:])

def bind_dialog_keys(win, close):
    def escape(event):
        close()
        return "break"
    def enter(event):
        if isinstance(event.widget, (tk.Button,)):
            event.widget.invoke()
            return "break"
    win.bind("<Escape>", escape)
    win.bind("<Return>", enter)
    win.bind("<KP_Enter>", enter)


def center_dialog(win, point=None):
    theme_dialog(win)
    # Center the outer window on the monitor where the dialog was requested.
    if point is None:
        point = win32gui.GetCursorPos()
    l, t, r, b = win32api.GetMonitorInfo(win32api.MonitorFromPoint(point, 2))["Work"]
    # Map invisibly so Windows can calculate the actual non-client frame.
    # Restore opacity only after the native window has been centered.
    win.attributes("-alpha", 0.0)
    win.update_idletasks()
    win.deiconify()
    win.update_idletasks()
    hwnd = win32gui.GetAncestor(win.winfo_id(), win32con.GA_ROOT)
    x1, y1, x2, y2 = win32gui.GetWindowRect(hwnd)
    win32gui.SetWindowPos(hwnd, 0, l + max(0, (r-l-(x2-x1))//2),
                          t + max(0, (b-t-(y2-y1))//2), 0, 0,
                          win32con.SWP_NOSIZE | win32con.SWP_NOZORDER | win32con.SWP_NOACTIVATE)
    win.update_idletasks()
    win.attributes("-alpha", 1.0)


def raise_dialog(win):
    theme_dialog(win)
    win.attributes("-topmost", win is webcam_dialog)
    win.deiconify()
    win.lift()
    win.focus_force()
    try:
        win32gui.SetForegroundWindow(win32gui.GetAncestor(win.winfo_id(), win32con.GA_ROOT))
    except Exception:
        pass


def audio_encoder_names():
    result = subprocess.run(["ffmpeg", "-hide_banner", "-encoders"], capture_output=True,
                            text=True, check=True, creationflags=subprocess.CREATE_NO_WINDOW)
    names = {"No audio": "none"}
    for line in result.stdout.splitlines():
        parts = line.split(None, 2)
        if len(parts) == 3 and len(parts[0]) == 6 and parts[0][0] == "A" and parts[1] != "=":
            names[f"{parts[2]} ({parts[1]})"] = parts[1]
    return names


def open_media_settings(kind):
    from tkinter import ttk
    if recording or processing:
        return
    existing = media_windows.get(kind)
    if existing is not None and existing.winfo_exists():
        raise_dialog(existing)
        return
    has_ffmpeg = bool(shutil.which("ffmpeg") or refresh_ffmpeg_path())
    if not has_ffmpeg:
        has_ffmpeg = require_ffmpeg()
        if not has_ffmpeg: use_avi_defaults()
    try:
        encoders = ffmpeg_encoders("V" if kind == "Video" else "A") if has_ffmpeg else []
    except Exception as e:
        messagebox.showerror("Encoder detection", str(e), parent=ui_root)
        return
    win = media_windows[kind] = tk.Toplevel(ui_root)
    win.withdraw()
    win.title(kind + " settings")
    win.resizable(False, False)
    x, y = win32gui.GetCursorPos()
    def px(n): return scaled_indicator_diameter(n, x, y)
    font = ("Segoe UI", -px(13))
    fields = []
    field_rows = {}
    def field(label, key, choices=None, minimum=0, maximum=1000000):
        row = len(fields)
        label_widget = tk.Label(win, text=label, font=font)
        label_widget.grid(row=row, column=0, sticky="w", padx=px(10), pady=px(5))
        var = tk.StringVar(win, value=str(media_settings[key]))
        if choices is None:
            widget = tk.Entry(win, textvariable=var, font=font, width=24)
        else:
            widget = ttk.Combobox(win, textvariable=var, values=choices, state="readonly", font=font, width=26)
        widget.grid(row=row, column=1, padx=px(10), pady=px(5), sticky="ew")
        def changed(*args):
            try:
                value = int(var.get()) if isinstance(MEDIA_DEFAULTS[key], int) else var.get()
                if isinstance(value, int) and not minimum <= value <= maximum: return
                if choices is not None and str(value) not in choices and not (key == "vfw" and value == ""): return
                media_settings[key] = value
                save_media()
            except (ValueError, OSError):
                pass
        var.trace_add("write", changed)
        field_rows[key] = (label_widget, widget)
        fields.append((key,var))
        return widget, var
    if kind == "Video":
        codecs = windows_codecs()
        print(f"Detected {len(codecs)} Windows video codecs ({ctypes.sizeof(ctypes.c_void_p)*8}-bit process): {list(codecs)}")
        field("Frame rate (FPS)", "fps", minimum=1, maximum=1000)
        if not has_ffmpeg:
            media_settings["source"] = "Installed Windows codecs"
            save_media()
        _, source = field("Encoder source", "source", ["FFmpeg encoders", "Installed Windows codecs"] if has_ffmpeg else ["Installed Windows codecs"])
        ff, _ = field("FFmpeg video encoder", "video", encoders)
        old_selection = media_settings["vfw"]
        if old_selection not in codecs and old_selection.endswith(")") and "(" in old_selection:
            old_tag = old_selection.rsplit("(", 1)[1][:-1].lower()
            media_settings["vfw"] = next((name for name, tag in codecs.items() if tag.lower() == old_tag), "")
        native, native_var = field("Windows video codec", "vfw", list(codecs))
        cont, _ = field("Output container", "container", ["mp4","mkv","avi","mov","webm"])
        crf, _ = field("CRF (x264 / x265)", "crf", minimum=0, maximum=51)
        preset, _ = field("Preset (x264 / x265)", "preset", ["ultrafast","superfast","veryfast","faster","fast","medium","slow","slower","veryslow"])
        field("Intermediate codec", "intermediate", ["Automatic", "Direct encoding", "Motion JPEG", "HuffYUV", "FFV1", "Uncompressed"])
        def configure():
            try: configure_vfw(win, codecs[native_var.get()])
            except Exception as e: messagebox.showerror("Codec configuration", str(e), parent=win)
        config_button = tk.Button(win, text="Configure codec...", font=font, command=configure)
        config_button.grid(row=len(fields), column=1, pady=px(5))
        status = tk.Label(win, font=font, text="")
        status.grid(row=len(fields)+1, column=0, columnspan=2, padx=px(10))
        # Keep row positions stable while disabling irrelevant controls.
        def refresh(*args):
            native_mode = source.get() == "Installed Windows codecs"
            for key in ("video", "container", "crf", "preset"):
                for widget in field_rows[key]:
                    if native_mode: widget.grid_remove()
                    else: widget.grid()
            for widget in (*field_rows["vfw"], config_button, status):
                if native_mode: widget.grid()
                else: widget.grid_remove()
            native.configure(state="readonly" if native_mode and codecs else "disabled")
            if native_mode:
                if codecs and native_var.get() not in codecs:
                    native_var.set(next(iter(codecs)))
                status.configure(text=f"{len(codecs)} Windows codecs detected" if codecs else f"No Windows codecs detected ({ctypes.sizeof(ctypes.c_void_p)*8}-bit process).")
            else:
                status.configure(text="")
            config_button.configure(state="normal" if native_mode and native_var.get() in codecs else "disabled")
        source.trace_add("write",refresh); native_var.trace_add("write",refresh); refresh()
        if not has_ffmpeg:
            for key in ("source", "intermediate"):
                for widget in field_rows[key]: widget.grid_remove()
    else:
        names = audio_encoder_names() if has_ffmpeg else {"No audio": "none", "PCM signed 16-bit (native AVI)": "pcm_s16le"}
        label_by_id = {v:k for k,v in names.items()}
        tk.Label(win, text="Audio encoder", font=font).grid(row=0,column=0,sticky="w",padx=px(10))
        codec = tk.StringVar(win, value=label_by_id.get(media_settings["audio"], media_settings["audio"]))
        cb = ttk.Combobox(win,textvariable=codec,values=list(names),state="readonly",font=font,width=44)
        cb.grid(row=0,column=1,padx=px(10),pady=px(5),sticky="ew")
        fields.append(("audio",codec))
        tk.Label(win,text="Attributes",font=font).grid(row=1,column=0,sticky="w",padx=px(10))
        attr = tk.StringVar(win,value="Custom / device default")
        attrs = ttk.Combobox(win,textvariable=attr,state="readonly",font=font,width=44)
        attrs.grid(row=1,column=1,padx=px(10),pady=px(5),sticky="ew")
        fields.append(("attributes",attr))
        bitrate, bv = field("Bitrate (kbps)", "bitrate", minimum=8, maximum=1536)
        rate, rv = field("Sample rate (0 = default)", "sample_rate", minimum=0, maximum=384000)
        channels, cv = field("Channels (0 = default)", "channels", ["0","1","2"])
        presets = {}
        def refresh_audio(*args):
            enc = names.get(codec.get())
            if enc is None: return
            media_settings["audio"] = enc
            save_media()
            presets.clear()
            # Conservative common FFmpeg presets, not native ACM formats.
            if enc in ("aac", "libmp3lame", "libopus", "flac", "alac", "pcm_s16le"):
                for hz in (44100,48000):
                    if enc == "libopus" and hz != 48000: continue
                    for ch in (1,2):
                        lossless = enc in ("flac","alac","pcm_s16le")
                        for kb in ([0] if lossless else ([64,96,128] if ch == 1 else [128,192,256,320])):
                            desc = f"{hz/1000:.3f} kHz, {'Mono' if ch == 1 else 'Stereo'}"
                            desc += (" — lossless" if lossless else f" — {kb} kbps")
                            presets[desc] = (hz,ch,kb)
            attrs.configure(values=["Custom / device default"]+list(presets),state="readonly" if enc != "none" else "disabled")
            attr.set("Custom / device default")
            bitrate.configure(state="disabled" if enc == "none" or enc.startswith("pcm_") or enc in ("flac","alac","wavpack") else "normal")
            rate.configure(state="disabled" if enc == "none" else "normal")
            channels.configure(state="disabled" if enc == "none" else "readonly")
        def apply_attr(event=None):
            if attr.get() in presets:
                hz,ch,kb = presets[attr.get()]
                rv.set(str(hz)); cv.set(str(ch))
                if kb: bv.set(str(kb))
        codec.trace_add("write",refresh_audio)
        attrs.bind("<<ComboboxSelected>>",apply_attr)
        refresh_audio()
        pa = pyaudio.PyAudio()
        try:
            devices = ["None", "Default playback device"] + sorted({d["name"] for d in pa.get_loopback_device_info_generator()})
            inputs = ["None", "Default recording device"] + sorted({d["name"] for d in recording_devices(pa)})
        finally:
            pa.terminate()
        class INITCOMMONCONTROLSEX(ctypes.Structure):
            _fields_ = [("dwSize", wintypes.DWORD), ("dwICC", wintypes.DWORD)]
        common = INITCOMMONCONTROLSEX(ctypes.sizeof(INITCOMMONCONTROLSEX), 4)
        ctypes.windll.comctl32.InitCommonControlsEx(ctypes.byref(common))
        volume_controls = []
        def volume_field(label, key, device_var):
            row = len(fields)
            tk.Label(win, text=label, font=font).grid(row=row, column=0, sticky="w", padx=px(10), pady=px(5))
            group = tk.Frame(win)
            group.grid(row=row, column=1, sticky="ew", padx=px(10))
            holder = tk.Frame(group, width=px(150), height=px(32))
            holder.pack(side="left", fill="x", expand=True)
            holder.pack_propagate(False)
            holder.update_idletasks()
            hwnd = win32gui.CreateWindowEx(0, "msctls_trackbar32", "", 0x50010001,
                0, 0, px(150), px(32), holder.winfo_id(), 0, 0, None)
            holder.bind("<Configure>", lambda event: win32gui.MoveWindow(hwnd, 0, 0, event.width, event.height, True) if win32gui.IsWindow(hwnd) and win32gui.GetClientRect(hwnd)[2:] != (event.width, event.height) else None)
            send = win32gui.SendMessage
            send(hwnd, 0x407, 0, 0)
            send(hwnd, 0x408, 1, 40)
            send(hwnd, 0x417, 0, 1)
            send(hwnd, 0x414, 1, 0)
            send(hwnd, 0x415, 0, 1)
            var = tk.IntVar(win, value=media_settings[key])
            value_label = tk.Label(group, font=font, width=6)
            reset_button = tk.Button(group, text="Reset", font=font, command=lambda: var.set(100))
            reset_button.pack(side="right", padx=(px(4), 0))
            value_label.pack(side="right")
            def changed(*args):
                value = max(0, min(1000, ((var.get() + 12) // 25) * 25))
                if var.get() != value:
                    var.set(value)
                if send(hwnd, 0x400, 0, 0) != value // 25:
                    send(hwnd, 0x405, 1, value // 25)
                value_label.configure(text=f"{value}%")
                if media_settings[key] != value:
                    media_settings[key] = value
                    try: save_media()
                    except OSError: pass
            def refresh(*args):
                enabled = device_var.get() != "None" and names.get(codec.get()) != "none"
                win32gui.EnableWindow(hwnd, enabled)
                reset_button.configure(state="normal" if enabled else "disabled")
                value_label.configure(fg=("#eeeeee" if enabled else "#888888") if dialog_dark() else ("SystemWindowText" if enabled else "SystemGrayText"))
            var.trace_add("write", changed)
            device_var.trace_add("write", refresh)
            codec.trace_add("write", refresh)
            fields.append((key, var))
            volume_controls.append((hwnd, var))
            changed(); refresh()
        def poll_volumes():
            if not win.winfo_exists(): return
            for hwnd, var in volume_controls:
                if win32gui.IsWindow(hwnd):
                    value = win32gui.SendMessage(hwnd, 0x400, 0, 0) * 25
                    if value != var.get(): var.set(value)
            win.after(25, poll_volumes)
        _, playback_var = field("Playback device", "device", devices)
        volume_field("Playback volume override", "playback_volume", playback_var)
        _, recording_var = field("Recording device", "recording_device", inputs)
        volume_field("Recording volume override", "recording_volume", recording_var)
        win.after(25, poll_volumes)
    bind_dialog_keys(win, win.destroy)
    def reset():
        defaults = ffmpeg_media_defaults(kind)
        for key,var in fields:
            if key == "attributes": continue
            if kind == "Video" and not has_ffmpeg and key not in ("fps", "vfw"): continue
            if kind == "Video" and not has_ffmpeg and key == "vfw": var.set(default_avi_codec()); continue
            if kind == "Audio" and key == "audio": var.set(label_by_id.get(defaults[key] if has_ffmpeg else "pcm_s16le", "PCM signed 16-bit (native AVI)"))
            else: var.set(str(defaults[key]))
        if kind == "Video" and has_ffmpeg:
            media_settings["avi_fallback"] = False
            save_media()
    buttons = tk.Frame(win)
    buttons.grid(row=len(fields)+2, column=0, columnspan=2, pady=px(10))
    tk.Button(buttons, text="Restore defaults", font=font, command=reset).pack(side="left", padx=px(5))
    tk.Button(buttons, text="Close", font=font, command=win.destroy).pack(side="left", padx=px(5))
    center_dialog(win, (x, y))
    raise_dialog(win)


def save_mouse_settings():
    try:
        os.makedirs(os.path.dirname(settings_path), exist_ok=True)
        with open(settings_path, "w", encoding="utf-8") as f:
            json.dump(mouse_settings, f, indent=2)
    except OSError as e:
        print("Could not save mouse settings:", e)
    if tray_icon:
        tray_icon.update_menu()


def toggle_mouse_setting(key):
    def change():
        mouse_settings[key] = not mouse_settings[key]
        save_mouse_settings()
    ui_queue.put(change)


preview_windows = []
preview_colors = {}
preview_class = None

def preview_wndproc(hwnd, msg, wp, lp):
    if msg == win32con.WM_TIMER and wp == 1:
        preview_windows[:] = [entry for entry in preview_windows if entry[0] != hwnd]
        destroy_preview(hwnd)
        return 0
    if msg == win32con.WM_NCHITTEST:
        return -1  # HTTRANSPARENT
    if msg == win32con.WM_MOUSEACTIVATE:
        return 3  # MA_NOACTIVATE
    if msg == win32con.WM_ERASEBKGND:
        return 1
    if msg == win32con.WM_PAINT:
        dc, ps = win32gui.BeginPaint(hwnd)
        brush = win32gui.CreateSolidBrush(preview_colors.get(hwnd, 0))
        try:
            win32gui.FillRect(dc, win32gui.GetClientRect(hwnd), brush)
        finally:
            win32gui.DeleteObject(brush)
            win32gui.EndPaint(hwnd, ps)
        return 0
    return win32gui.DefWindowProc(hwnd, msg, wp, lp)

def destroy_preview(hwnd):
    ctypes.windll.user32.KillTimer(ctypes.c_void_p(int(hwnd)), ctypes.c_size_t(1))
    win32gui.ShowWindow(hwnd, win32con.SW_HIDE)
    win32gui.DestroyWindow(hwnd)
    preview_colors.pop(hwnd, None)



def active_recording():
    return recording and not paused.is_set() and not stop_event.is_set()


def preview_enabled():
    if not application_enabled or selecting:
        return False
    return (mouse_settings["capture"] and mouse_settings["indicators"]
            and not selecting
            and (active_recording() or mouse_settings["idle_indicators"]))


def hide_previews():
    for hwnd, expiry in preview_windows:
        destroy_preview(hwnd)
    preview_windows.clear()


def scaled_indicator_diameter(diameter, x, y):
    # Settings use logical pixels (96 DPI); scale at the click's monitor.
    dpi = 96
    try:
        monitor = win32api.MonitorFromPoint((int(x), int(y)), 2)
        get_dpi = ctypes.windll.shcore.GetDpiForMonitor
        get_dpi.argtypes = [ctypes.c_void_p, ctypes.c_int,
                            ctypes.POINTER(ctypes.c_uint), ctypes.POINTER(ctypes.c_uint)]
        get_dpi.restype = ctypes.c_long
        dx, dy = ctypes.c_uint(), ctypes.c_uint()
        if get_dpi(int(monitor), 0, ctypes.byref(dx), ctypes.byref(dy)) == 0 and dx.value:
            dpi = dx.value
    except (OSError, AttributeError, TypeError, ValueError, win32api.error):
        pass
    return max(2, round(diameter * dpi / 96))


def show_preview(x, y, name, timestamp):
    if not preview_enabled():
        return
    cfg = mouse_settings.copy()
    expiry = timestamp + cfg["duration"] / 1000
    if expiry <= time.monotonic():
        return
    size = scaled_indicator_diameter(cfg["diameter"], x, y)
    radius = size // 2
    global preview_class
    hwnd = None
    try:
        instance = win32api.GetModuleHandle(None)
        if preview_class is None:
            wc = win32gui.WNDCLASS()
            wc.hInstance = instance
            wc.lpszClassName = "BrilliantScreenRecorderClickPreview"
            wc.lpfnWndProc = preview_wndproc
            preview_class = win32gui.RegisterClass(wc)
        hwnd = win32gui.CreateWindowEx(
            win32con.WS_EX_LAYERED | win32con.WS_EX_TRANSPARENT |
            win32con.WS_EX_TOOLWINDOW | win32con.WS_EX_TOPMOST | 0x08000000,
            preview_class, "", win32con.WS_POPUP,
            x-radius, y-radius, size, size, 0, 0, instance, None)
        color = cfg[name].lstrip("#")
        preview_colors[hwnd] = win32api.RGB(*(int(color[i:i+2], 16) for i in (0, 2, 4)))
        win32gui.SetLayeredWindowAttributes(hwnd, 0,
            round(255 * cfg["opacity"] / 100), win32con.LWA_ALPHA)
        create_region = ctypes.windll.gdi32.CreateEllipticRgn
        create_region.argtypes = [ctypes.c_int] * 4
        create_region.restype = ctypes.c_void_p
        region = create_region(0, 0, size, size)
        if not region:
            raise RuntimeError("Could not create click preview region")
        set_region = ctypes.windll.user32.SetWindowRgn
        set_region.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int]
        set_region.restype = ctypes.c_int
        if not set_region(int(hwnd), int(region), 1):
            win32gui.DeleteObject(region)
            raise RuntimeError("Could not shape click preview")
        # Exclude the desktop preview from capture; video indicators are composited separately.
        affinity = ctypes.windll.user32.SetWindowDisplayAffinity
        affinity.argtypes = [ctypes.c_void_p, ctypes.c_uint]
        affinity.restype = ctypes.c_int
        excluded = affinity(int(hwnd), 0x11)
        if not excluded and active_recording():
            destroy_preview(hwnd)
            print("Click preview unavailable during recording: capture exclusion failed.")
            return
        win32gui.SetWindowPos(hwnd, win32con.HWND_TOPMOST,
            x-radius, y-radius, size, size,
            win32con.SWP_NOACTIVATE | win32con.SWP_SHOWWINDOW)
        win32gui.InvalidateRect(hwnd, None, True)
        win32gui.UpdateWindow(hwnd)
        preview_windows.append((hwnd, expiry))
        # Native window timers continue dispatching inside ChooseColor's modal loop.
        timer = ctypes.windll.user32.SetTimer
        timer.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint, ctypes.c_void_p]
        timer.restype = ctypes.c_size_t
        if not timer(int(hwnd), 1, max(1, round((expiry-time.monotonic())*1000)), None):
            preview_windows.pop()
            destroy_preview(hwnd)
            raise ctypes.WinError()
    except Exception as e:
        if hwnd and win32gui.IsWindow(hwnd):
            destroy_preview(hwnd)
        print("Click preview error:", e)


def update_previews():
    if not preview_enabled():
        hide_previews()
        return
    now = time.monotonic()
    for entry in preview_windows[:]:
        hwnd, expiry = entry
        if now >= expiry:
            destroy_preview(hwnd)
            preview_windows.remove(entry)


def mouse_click(x, y, button, pressed):
    if not application_enabled or not pressed or not mouse_settings["capture"] or not mouse_settings["indicators"]:
        return
    name = {Button.left: "left", Button.right: "right", Button.middle: "middle"}.get(button)
    if not name:
        return
    timestamp = time.monotonic()
    if recording and not paused.is_set() and not stop_event.is_set():
        with click_lock:
            click_events.append((timestamp, int(x), int(y), name))
    if preview_enabled():
        ui_queue.put(lambda: show_preview(int(x), int(y), name, timestamp))


def clear_clicks():
    with click_lock:
        click_events.clear()


def draw_clicks(frame, area, cfg):
    now = time.monotonic()
    with click_lock:
        click_events[:] = [e for e in click_events if now-e[0] < cfg["duration"]/1000]
        events = click_events[:]
    alpha = cfg["opacity"]/100
    h, w = frame.shape[:2]
    for _, x, y, name in events:
        size = scaled_indicator_diameter(cfg["diameter"], x, y)
        radius = size // 2
        x -= area["left"]; y -= area["top"]
        l, t = max(0,x-radius-1), max(0,y-radius-1)
        r, b = min(w,x+radius+2), min(h,y+radius+2)
        if l >= r or t >= b:
            continue
        mask = np.zeros((b-t,r-l), np.uint8)
        cv2.circle(mask, (2*(x-l)-int(size % 2 == 0), 2*(y-t)-int(size % 2 == 0)), size-1, 255, -1, cv2.LINE_AA, shift=1)
        a = mask.astype(np.float32)[:,:,None]*(alpha/255)
        c = cfg[name].lstrip("#")
        color = np.array([int(c[i:i+2],16) for i in (4,2,0)], np.float32)
        roi = frame[t:b,l:r]
        roi[:] = np.rint(roi*(1-a)+color*a).astype(np.uint8)


def draw_cursor(frame, area):
    flags, handle, (x, y) = win32gui.GetCursorInfo()
    if not flags & 1 or not handle:
        return
    gdi = ctypes.WinDLL("gdi32", use_last_error=True)
    user = ctypes.WinDLL("user32", use_last_error=True)
    H = ctypes.c_void_p
    I = ctypes.c_int
    U = ctypes.c_uint
    def api(dll, name, result, *args):
        f = getattr(dll, name)
        f.restype = result
        f.argtypes = args
        return f
    get_object = api(gdi, "GetObjectW", I, H, I, H)
    delete_object = api(gdi, "DeleteObject", I, H)
    create_dc = api(gdi, "CreateCompatibleDC", H, H)
    delete_dc = api(gdi, "DeleteDC", I, H)
    select = api(gdi, "SelectObject", H, H, H)
    create_dib = api(gdi, "CreateDIBSection", H, H, H, U,
                     ctypes.POINTER(H), H, U)
    draw = api(user, "DrawIconEx", I, H, I, I, H, I, I, U, H, U)
    flush = api(gdi, "GdiFlush", I)
    class BITMAP(ctypes.Structure):
        _fields_ = [("bmType", wintypes.LONG), ("bmWidth", wintypes.LONG),
                    ("bmHeight", wintypes.LONG), ("bmWidthBytes", wintypes.LONG),
                    ("bmPlanes", wintypes.WORD), ("bmBitsPixel", wintypes.WORD),
                    ("bmBits", H)]
    _, hx, hy, mask, bitmap = win32gui.GetIconInfo(handle)
    try:
        info = BITMAP()
        if not get_object(int(bitmap or mask), ctypes.sizeof(info), ctypes.byref(info)):
            raise ctypes.WinError(ctypes.get_last_error())
        w, h = info.bmWidth, info.bmHeight
        if not bitmap:
            h //= 2
    finally:
        for obj in (mask, bitmap):
            if obj:
                delete_object(int(obj))
    x -= hx + area["left"]
    y -= hy + area["top"]
    fh, fw = frame.shape[:2]
    l, t, r, b = max(0,x), max(0,y), min(fw,x+w), min(fh,y+h)
    if l >= r or t >= b or w <= 0 or h <= 0:
        return
    # Draw directly onto a top-down 32-bit DIB containing the captured pixels.
    # Windows handles alpha cursors and legacy AND/XOR masks itself.
    import struct
    header = ctypes.create_string_buffer(40)
    struct.pack_into("<IiiHHIIiiII", header, 0, 40,w,-h,1,32,0,w*h*4,0,0,0,0)
    dc = create_dc(None)
    if not dc:
        raise ctypes.WinError(ctypes.get_last_error())
    dib = old = None
    try:
        bits = H()
        dib = create_dib(dc, header, 0, ctypes.byref(bits), None, 0)
        if not dib or not bits.value:
            raise ctypes.WinError(ctypes.get_last_error())
        old = select(dc, dib)
        if not old or old == H(-1).value:
            old = None
            raise ctypes.WinError(ctypes.get_last_error())
        pixels = np.ctypeslib.as_array((ctypes.c_ubyte * (w*h*4)).from_address(bits.value)).reshape(h,w,4)
        pixels[:] = 0
        roi = pixels[t-y:b-y,l-x:r-x,:3]
        roi[:] = frame[t:b,l:r]
        if not draw(dc, 0, 0, int(handle), w, h, 0, None, 3):
            raise ctypes.WinError(ctypes.get_last_error())
        flush()
        frame[t:b,l:r] = roi
    finally:
        if old:
            select(dc, old)
        if dib:
            delete_object(dib)
        delete_dc(dc)


cursor_error_reported = False


def render_mouse(frame, area):
    global cursor_error_reported
    cfg = mouse_settings.copy()
    if not cfg["capture"]:
        return
    if cfg["indicators"] and cfg["layer"] == "below":
        draw_clicks(frame, area, cfg)
    try:
        draw_cursor(frame, area)
    except Exception as e:
        if not cursor_error_reported:
            print("Cursor rendering error:", repr(e))
            cursor_error_reported = True
    if cfg["indicators"] and cfg["layer"] == "above":
        draw_clicks(frame, area, cfg)


# Keep custom palette slots separate from other applications.
custom_colors = (wintypes.DWORD * 16)(*([0xFFFFFF] * 16))


def choose_classic_color(choose, cc):
    # Request the classic common-dialog style without changing the rest of the UI.
    class ACTCTX(ctypes.Structure):
        _fields_ = [("cbSize", wintypes.ULONG), ("dwFlags", wintypes.DWORD),
                    ("lpSource", wintypes.LPCWSTR), ("wProcessorArchitecture", wintypes.USHORT),
                    ("wLangId", wintypes.USHORT), ("lpAssemblyDirectory", wintypes.LPCWSTR),
                    ("lpResourceName", wintypes.LPCWSTR), ("lpApplicationName", wintypes.LPCWSTR),
                    ("hModule", wintypes.HMODULE)]
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateActCtxW.argtypes = [ctypes.POINTER(ACTCTX)]
    kernel.CreateActCtxW.restype = wintypes.HANDLE
    kernel.ActivateActCtx.argtypes = [wintypes.HANDLE, ctypes.POINTER(ctypes.c_size_t)]
    kernel.ActivateActCtx.restype = wintypes.BOOL
    kernel.DeactivateActCtx.argtypes = [wintypes.DWORD, ctypes.c_size_t]
    kernel.ReleaseActCtx.argtypes = [wintypes.HANDLE]
    manifest = '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><assembly xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0"><assemblyIdentity type="win32" name="BrilliantScreenRecorder.ClassicColor" version="1.0.0.0" processorArchitecture="*"/></assembly>'
    with tempfile.TemporaryDirectory() as directory:
        path = os.path.join(directory, "classic.manifest")
        with open(path, "w", encoding="utf-8") as file:
            file.write(manifest)
        context = ACTCTX()
        context.cbSize = ctypes.sizeof(context)
        context.lpSource = path
        handle = kernel.CreateActCtxW(ctypes.byref(context))
        if not handle or handle == ctypes.c_void_p(-1).value:
            return choose(ctypes.byref(cc))
        cookie = ctypes.c_size_t()
        active = False
        try:
            active = bool(kernel.ActivateActCtx(handle, ctypes.byref(cookie)))
            return choose(ctypes.byref(cc))
        finally:
            if active:
                kernel.DeactivateActCtx(0, cookie)
            kernel.ReleaseActCtx(handle)


def choose_indicator_color(parent, color):
    class CHOOSECOLOR(ctypes.Structure):
        _fields_ = [("lStructSize", wintypes.DWORD), ("hwndOwner", wintypes.HWND),
                    ("hInstance", wintypes.HWND), ("rgbResult", wintypes.DWORD),
                    ("lpCustColors", ctypes.POINTER(wintypes.DWORD)),
                    ("Flags", wintypes.DWORD), ("lCustData", ctypes.c_ssize_t),
                    ("lpfnHook", ctypes.c_void_p), ("lpTemplateName", wintypes.LPCWSTR)]
    cc = CHOOSECOLOR()
    cc.lStructSize = ctypes.sizeof(cc)
    cc.hwndOwner = int(win32gui.GetAncestor(parent.winfo_id(), win32con.GA_ROOT))
    r, g, b = (int(color[i:i+2], 16) for i in (1, 3, 5))
    cc.rgbResult = r | (g << 8) | (b << 16)
    cc.lpCustColors = custom_colors
    cc.Flags = 0x1 | 0x2  # RGBINIT | FULLOPEN
    choose = ctypes.windll.comdlg32.ChooseColorW
    choose.argtypes = [ctypes.POINTER(CHOOSECOLOR)]
    choose.restype = wintypes.BOOL
    if choose_classic_color(choose, cc):
        return "#{:02x}{:02x}{:02x}".format(cc.rgbResult & 255, (cc.rgbResult >> 8) & 255, (cc.rgbResult >> 16) & 255)
    return None


def open_mouse_settings():
    global settings_window
    if settings_window is not None and settings_window.winfo_exists():
        raise_dialog(settings_window)
        return
    win = settings_window = tk.Toplevel(ui_root)
    win.withdraw()
    win.title("Mouse click settings")
    win.resizable(False, False)
    x, y = win32gui.GetCursorPos()
    def px(n):
        return scaled_indicator_diameter(n, x, y)
    font = ("Segoe UI", -px(13))
    layer = tk.StringVar(win, value=mouse_settings["layer"])
    colors = {k: mouse_settings[k] for k in ("left", "right", "middle")}
    # Native common-control trackbars embedded in Tk frames.
    class INITCOMMONCONTROLSEX(ctypes.Structure):
        _fields_ = [("dwSize", wintypes.DWORD), ("dwICC", wintypes.DWORD)]
    common = INITCOMMONCONTROLSEX(ctypes.sizeof(INITCOMMONCONTROLSEX), 4)
    ctypes.windll.comctl32.InitCommonControlsEx(ctypes.byref(common))
    win.grid_columnconfigure(1, weight=1)
    toggle_vars = {key: tk.BooleanVar(win, value=mouse_settings[key])
                   for key in ("capture", "indicators", "idle_indicators")}
    toggle_checks = {}
    def sync_toggles():
        for key, var in toggle_vars.items():
            if var.get() != mouse_settings[key]:
                var.set(mouse_settings[key])
        allowed = application_enabled and not processing
        for key, enabled in (("capture", allowed),
                             ("indicators", allowed and mouse_settings["capture"]),
                             ("idle_indicators", allowed and mouse_settings["capture"] and mouse_settings["indicators"])):
            toggle_checks[key].state(["!disabled"] if enabled else ["disabled"])
    def change_toggle(key):
        mouse_settings[key] = bool(toggle_vars[key].get())
        save_mouse_settings()
        sync_toggles()
    for key, text, row, col in (
        ("capture", "Capture mouse cursor", 0, 0),
        ("indicators", "Show mouse clicks", 0, 1),
        ("idle_indicators", "Show mouse clicks when not recording", 1, 1)):
        check = ttk.Checkbutton(win, text=text, variable=toggle_vars[key],
                                command=lambda k=key: change_toggle(k))
        check.grid(row=row, column=col, sticky="w", padx=px(12),
                   pady=(px(10), 0) if row == 0 else (0, px(6)))
        toggle_checks[key] = check
    sync_toggles()
    scales = {}
    labels = {}
    def send(hwnd, message, w=0, l=0):
        return win32gui.SendMessage(hwnd, message, w, l)
    class NativeScale:
        def __init__(self, parent, lo, hi, step, value):
            self.lo, self.hi, self.step = lo, hi, step
            parent.update_idletasks()
            self.hwnd = win32gui.CreateWindowEx(
                0, "msctls_trackbar32", "", 0x50010001,
                0, 0, px(150), px(32), parent.winfo_id(), 0, 0, None)
            send(self.hwnd, 0x407, 0, 0)  # TBM_SETRANGEMIN
            send(self.hwnd, 0x408, 1, (hi-lo)//step)  # TBM_SETRANGEMAX
            send(self.hwnd, 0x417, 0, 1)  # TBM_SETLINESIZE
            send(self.hwnd, 0x414, 5, 0)  # TBM_SETTICFREQ
            self.set(value)
        def get(self):
            return self.lo + self.step * send(self.hwnd, 0x400)
        def set(self, value):
            send(self.hwnd, 0x405, 1, max(0, min((self.hi-self.lo)//self.step, round((value-self.lo)/self.step))))
    for row, (key, label, lo, hi, step) in enumerate((("diameter", "Diameter (px * Desktop scaling)", 10, 150, 2), ("opacity", "Opacity (%)", 5, 100, 5), ("duration", "On-screen time (ms)", 100, 2000, 50))):
        tk.Label(win, text=label, font=font).grid(row=row+2, column=0, sticky="w", padx=px(12), pady=(px(10), 0) if row == 0 else 0)
        group = tk.Frame(win)
        group.grid(row=row+2, column=1, padx=px(12), sticky="e", pady=(px(10), 0) if row == 0 else 0)
        holder = tk.Frame(group, width=px(150), height=px(32))
        holder.pack(side="left")
        holder.pack_propagate(False)
        scales[key] = NativeScale(holder, lo, hi, step, mouse_settings[key])
        labels[key] = tk.Label(group, text=str(scales[key].get()), font=font, width=4)
        labels[key].pack(side="left")
    tk.Label(win, text="Circle overlay", font=font).grid(row=5, column=0, sticky="w", padx=px(12))
    f = tk.Frame(win); f.grid(row=5, column=1, sticky="e", padx=px(12))
    radios = {}
    def refresh_radios():
        for key, canvas in radios.items():
            canvas.delete("all")
            canvas.create_oval(px(2), px(2), px(16), px(16), outline="#555555", fill="white", width=px(1))
            if layer.get() == key:
                canvas.create_oval(px(6), px(6), px(12), px(12), fill="#222222", outline="")
    def select_layer(key):
        layer.set(key); refresh_radios(); apply()
    for key in ("below", "above"):
        row = tk.Frame(f); row.pack(anchor="w", pady=px(2))
        canvas = tk.Canvas(row, width=px(18), height=px(18), highlightthickness=0, takefocus=True)
        canvas.pack(side="left")
        label = tk.Label(row, text=key.title()+" cursor", font=font)
        label.pack(side="left")
        for widget in (canvas, label):
            widget.bind("<Button-1>", lambda event, k=key: select_layer(k))
        canvas.bind("<space>", lambda event, k=key: select_layer(k))
        radios[key] = canvas
    refresh_radios()
    buttons = {}
    def choose(key):
        hide_previews()
        color = choose_indicator_color(win, colors[key])
        if color:
            colors[key] = color
            buttons[key].configure(bg=color, activebackground=color)
            apply()
    for row, key in enumerate(("left", "right", "middle"), 6):
        tk.Label(win, text=key.title()+" click color", font=font).grid(row=row, column=0, sticky="w", padx=px(12), pady=px(4))
        holder = tk.Frame(win, width=px(30), height=px(30))
        holder.grid(row=row, column=1, sticky="e", padx=px(12), pady=px(3))
        holder.pack_propagate(False)
        buttons[key] = tk.Button(holder, bg=colors[key], activebackground=colors[key], command=lambda k=key: choose(k))
        buttons[key].pack(fill="both", expand=True)
    def reset():
        for k, scale in scales.items(): scale.set(DEFAULT_MOUSE[k])
        layer.set(DEFAULT_MOUSE["layer"]); refresh_radios()
        for k in colors:
            colors[k] = DEFAULT_MOUSE[k]; buttons[k].configure(bg=colors[k], activebackground=colors[k])
        apply()
    def apply(*_):
        updated = {k: int(scale.get()) for k, scale in scales.items()}
        updated.update(colors, layer=layer.get())
        if all(mouse_settings[k] == v for k, v in updated.items()):
            return
        mouse_settings.update(updated)
        clear_clicks(); hide_previews(); save_mouse_settings()
    def poll_trackbars():
        if not win.winfo_exists():
            return
        sync_toggles()
        for key, scale in scales.items():
            labels[key].configure(text=str(scale.get()))
        apply()
        nonlocal poll_id
        poll_id = win.after(25, poll_trackbars)
    poll_id = win.after(25, poll_trackbars)
    f = tk.Frame(win); f.grid(row=9, column=0, columnspan=2, pady=px(12))
    tk.Button(f, text="Restore defaults", font=font, command=reset).pack(side="left", padx=px(5))
    def close():
        win.after_cancel(poll_id)
        apply(); win.destroy()
    tk.Button(f, text="Close", font=font, command=close).pack(side="left", padx=px(5))
    bind_dialog_keys(win, close)
    win.protocol("WM_DELETE_WINDOW", close)
    win.update_idletasks()
    w, h = max(win.winfo_reqwidth(), px(460)), win.winfo_reqheight()
    win.geometry(f"{w}x{h}")
    center_dialog(win, (x, y))
    raise_dialog(win)


def get_virtual_screen():
    x = win32api.GetSystemMetrics(win32con.SM_XVIRTUALSCREEN)
    y = win32api.GetSystemMetrics(win32con.SM_YVIRTUALSCREEN)
    w = win32api.GetSystemMetrics(win32con.SM_CXVIRTUALSCREEN)
    h = win32api.GetSystemMetrics(win32con.SM_CYVIRTUALSCREEN)

    return {
        "left": x,
        "top": y,
        "width": w,
        "height": h
    }


def get_window_area(x, y):

    hwnd = win32gui.WindowFromPoint((x, y))

    if not hwnd:
        return None

    root = win32gui.GetAncestor(hwnd, win32con.GA_ROOT)

    if not root:
        root = hwnd

    # Detect desktop and taskbar
    current = hwnd
    desktop_classes = {"Progman", "WorkerW"}
    taskbar_classes = {"Shell_TrayWnd", "Shell_SecondaryTrayWnd"}

    for _ in range(10):
        if not current:
            break

        try:
            class_name = win32gui.GetClassName(current)

            if class_name in taskbar_classes:
                l, t, r, b = win32gui.GetWindowRect(current)
                return {"left": l, "top": t, "width": r-l, "height": b-t, "inner": True}
            if class_name in desktop_classes:
                monitor = win32api.MonitorFromPoint((x, y), 2)
                l, t, r, b = win32api.GetMonitorInfo(monitor)["Work"]
                return {"left": l, "top": t, "width": r-l, "height": b-t, "inner": True, "desktop": True}

            current = win32gui.GetParent(current)

        except Exception:
            break

    try:
        # Layered webcam windows may include a large transparent canvas.
        # Select the displayed mask rectangle, not the backing window.
        overlay_rect = None
        if root == webcam_hwnd and webcam_rect is not None:
            overlay_rect = webcam_rect
        else:
            for location, (fade_hwnd, surface, alpha) in webcam_outgoing.items():
                if root == fade_hwnd:
                    overlay_rect = location[2]
                    break
        if overlay_rect is not None:
            left, top, width, height = map(round, overlay_rect)
            right, bottom = left + width, top + height
        else:
            client = win32gui.GetClientRect(root)
            cl, ct = win32gui.ClientToScreen(root, (client[0], client[1]))
            cr, cb = win32gui.ClientToScreen(root, (client[2], client[3]))
            if cl <= x < cr and ct <= y < cb:
                left, top, right, bottom = cl, ct, cr, cb
            else:
                rect = wintypes.RECT()
                result = ctypes.windll.dwmapi.DwmGetWindowAttribute(
                    wintypes.HWND(root), 9, ctypes.byref(rect), ctypes.sizeof(rect))
                if result == 0:
                    left, top, right, bottom = rect.left, rect.top, rect.right, rect.bottom
                else:
                    left, top, right, bottom = win32gui.GetWindowRect(root)
    except Exception:
        return None

    # Clip to the virtual desktop
    screen = get_virtual_screen()

    left = max(left, screen["left"])
    top = max(top, screen["top"])

    right = min(right, screen["left"] + screen["width"])
    bottom = min(bottom, screen["top"] + screen["height"])

    width = right - left
    height = bottom - top

    if width < 2 or height < 2:
        return None

    return {
        "left": left,
        "top": top,
        "width": width,
        "height": height
    }


def show_outline(area, color="#00FF00"):
    global outline_area, outline_color
    if area == outline_area and color == outline_color:
        return
    outline_color = color
    outline_area = area.copy() if area else None
    for window in outline_windows:
        hwnd = win32gui.GetAncestor(window.winfo_id(), win32con.GA_ROOT)
        win32gui.ShowWindow(hwnd, win32con.SW_HIDE)
    if not area:
        return
    x, y, w, h = (area[k] for k in ("left", "top", "width", "height"))
    b = 3
    # Keep each edge inside the selection if it touches a virtual-screen edge.
    screen = get_virtual_screen()
    sl, st, sw, sh = (screen[k] for k in ("left", "top", "width", "height"))
    inner = area.get("inner", False)
    lx = x if inner or x-b < sl else x-b
    ty = y if inner or y-b < st else y-b
    rx = x+w-b if inner or x+w+b > sl+sw else x+w
    by = y+h-b if inner or y+h+b > st+sh else y+h
    strips = [(lx, ty, rx+b-lx, b), (lx, by, rx+b-lx, b),
              (lx, ty+b, b, by-ty-b), (rx, ty+b, b, by-ty-b)]
    for window, (sx, sy, sw, sh) in zip(outline_windows, strips):
        if sw <= 0 or sh <= 0:
            continue
        window.configure(bg=color)
        window.update_idletasks()
        hwnd = win32gui.GetAncestor(window.winfo_id(), win32con.GA_ROOT)
        style = win32gui.GetWindowLong(hwnd, win32con.GWL_EXSTYLE)
        win32gui.SetWindowLong(hwnd, win32con.GWL_EXSTYLE,
            style | win32con.WS_EX_LAYERED | win32con.WS_EX_TRANSPARENT |
            win32con.WS_EX_TOOLWINDOW | 0x08000000)
        win32gui.SetLayeredWindowAttributes(hwnd, 0, 255, win32con.LWA_ALPHA)
        win32gui.SetWindowPos(hwnd, win32con.HWND_TOPMOST, sx, sy, sw, sh,
            win32con.SWP_NOACTIVATE | win32con.SWP_SHOWWINDOW)


def select_full_screen():
    ui_queue.put(begin_full_screen)


def begin_full_screen():
    global selected_area
    if not application_enabled: return
    if recording:
        return
    if selecting:
        finish_selection(False)
    selected_area = get_virtual_screen()
    selected_area["inner"] = True
    if tray_icon: tray_icon.update_menu()
    show_outline(selected_area, "#FF0000")
    print(f"Full screen selected: {selected_area['width']}x{selected_area['height']}")


def select_window():
    ui_queue.put(begin_selection)


def custom_area(origin, point):
    x, y = origin
    px, py = point
    if max(abs(px-x), abs(py-y)) < 4:
        return None
    left, right = sorted((x, px))
    top, bottom = sorted((y, py))
    screen = get_virtual_screen()
    left = max(left, screen["left"])
    top = max(top, screen["top"])
    right = min(right, screen["left"] + screen["width"])
    bottom = min(bottom, screen["top"] + screen["height"])
    if right-left < 2 or bottom-top < 2:
        return None
    return {"left": left, "top": top, "width": right-left, "height": bottom-top}


def show_dim(area):
    global dim_area
    screen = get_virtual_screen()
    x,y,w,h = (screen[k] for k in ("left","top","width","height"))
    hole = None
    if area:
        l = max(0, area["left"]-x); t = max(0, area["top"]-y)
        r = min(w, area["left"]+area["width"]-x)
        b = min(h, area["top"]+area["height"]-y)
        if r > l and b > t:
            hole = (l,t,r,b)
    inside = bool(area and area.get("inner", False))
    key = (x,y,w,h,hole,inside)
    if key == dim_area:
        return
    # One stationary layered window, with a single region update per change.
    # A second stationary window draws the green border as a region.
    gdi = ctypes.windll.gdi32
    user = ctypes.windll.user32
    gdi.CreateRectRgn.argtypes = [ctypes.c_int]*4
    gdi.CreateRectRgn.restype = ctypes.c_void_p
    gdi.CombineRgn.argtypes = [ctypes.c_void_p]*3 + [ctypes.c_int]
    gdi.CombineRgn.restype = ctypes.c_int
    gdi.DeleteObject.argtypes = [ctypes.c_void_p]
    user.SetWindowRgn.argtypes = [wintypes.HWND, ctypes.c_void_p, wintypes.BOOL]
    user.SetWindowRgn.restype = ctypes.c_int
    def region(hwnd, outer, cut=None):
        rg = gdi.CreateRectRgn(*outer)
        if not rg:
            raise OSError("Cannot create selection region")
        if cut:
            inner = gdi.CreateRectRgn(*cut)
            if not inner:
                gdi.DeleteObject(rg)
                raise OSError("Cannot create selection opening")
            result = gdi.CombineRgn(rg, rg, inner, 4) # RGN_DIFF
            gdi.DeleteObject(inner)
            if not result:
                gdi.DeleteObject(rg)
                raise OSError("Cannot combine selection regions")
        if not user.SetWindowRgn(hwnd, rg, True):
            gdi.DeleteObject(rg)
            raise OSError("Cannot apply selection region")
        # Windows owns rg after a successful SetWindowRgn.
    for i, window in enumerate(dim_windows[:2]):
        hwnd = win32gui.GetAncestor(window.winfo_id(), win32con.GA_ROOT)
        if dim_area is None or dim_area[:4] != key[:4]:
            style = win32gui.GetWindowLong(hwnd, win32con.GWL_EXSTYLE)
            win32gui.SetWindowLong(hwnd, win32con.GWL_EXSTYLE, style | win32con.WS_EX_LAYERED | win32con.WS_EX_TRANSPARENT | win32con.WS_EX_TOOLWINDOW | 0x08000000)
            win32gui.SetLayeredWindowAttributes(hwnd, 0, 145 if i == 0 else 255, win32con.LWA_ALPHA)
            win32gui.SetWindowPos(hwnd, win32con.HWND_TOPMOST, x,y,w,h, win32con.SWP_NOACTIVATE)
        if i == 0:
            region(hwnd, (0,0,w,h), hole)
        elif hole:
            l,t,r,b = hole
            # Move clipped border edges inward, retaining the original hole.
            lx = l if inside or l < 3 else l-3
            ty = t if inside or t < 3 else t-3
            rx = r-3 if inside or r+3 > w else r
            by = b-3 if inside or b+3 > h else b
            outer = (lx, ty, rx+3, by+3)
            cut = (lx+3, ty+3, rx, by)
            region(hwnd, outer, cut if cut[2]>cut[0] and cut[3]>cut[1] else None)
        else:
            region(hwnd, (0,0,0,0))
        if not win32gui.IsWindowVisible(hwnd):
            win32gui.SetWindowPos(hwnd, win32con.HWND_TOPMOST, 0,0,0,0, win32con.SWP_NOMOVE | win32con.SWP_NOSIZE | win32con.SWP_NOACTIVATE | win32con.SWP_SHOWWINDOW)
    dim_area = key


def hide_dim():
    global dim_area
    dim_area = None
    for window in dim_windows:
        hwnd = win32gui.GetAncestor(window.winfo_id(), win32con.GA_ROOT)
        win32gui.ShowWindow(hwnd, win32con.SW_HIDE)


def begin_selection():
    global selecting, selection_listener, hover_area, drag_origin, drag_desktop
    if not application_enabled: return
    if processing or recording or selecting:
        return
    hide_previews()
    selecting = True
    drag_origin = drag_desktop = None
    hover_area = get_window_area(*win32gui.GetCursorPos())
    print("Click to select a window, or drag anywhere. Esc cancels.")
    def handle_click(x, y, pressed):
        global drag_origin, drag_desktop
        if not selecting:
            return
        if pressed:
            drag_origin = (x,y)
            drag_desktop = get_window_area(x,y) or hover_area
        elif drag_origin is not None:
            area = custom_area(drag_origin, (x,y)) or drag_desktop
            finish_selection(True, area)
    def filter_event(msg, data):
        # Suppress button and wheel events, not pointer movement.
        if msg in (0x201,0x202,0x203,0x204,0x205,0x206,0x207,0x208,0x209,0x20A,0x20B,0x20C,0x20D,0x20E):
            if msg in (0x201,0x202):
                x,y,pressed = int(data.pt.x),int(data.pt.y),msg == 0x201
                ui_queue.put(lambda: handle_click(x,y,pressed))
            selection_listener.suppress_event()
        return True
    selection_listener = mouse.Listener(win32_event_filter=filter_event)
    selection_listener.start()
    show_outline(None)
    show_dim(hover_area)


def finish_selection(confirm, area=None):
    global selecting, selected_area, selection_listener, drag_origin, drag_desktop
    if not selecting:
        return
    selecting = False
    hide_dim()
    drag_origin = drag_desktop = None
    if selection_listener:
        selection_listener.stop()
        selection_listener = None
    if confirm:
        if area:
            selected_area = area
            if tray_icon: tray_icon.update_menu()
            print(f"Selected area: {area['width']}x{area['height']}")
    show_outline(selected_area, "#FF0000")


def ui_tick():
    global hover_area
    while True:
        try:
            action = ui_queue.get_nowait()
        except queue.Empty:
            break
        action()
    update_tray_visual()
    try: key_tick()
    except Exception as e: print("Keystrokes overlay:", e)
    if not application_enabled:
        ui_root.after(50, ui_tick)
        return
    if selecting:
        try:
            point = win32gui.GetCursorPos()
            if drag_origin is not None:
                hover_area = custom_area(drag_origin, point) or drag_desktop
            else:
                hover_area = get_window_area(*point)
            show_dim(hover_area)
        except Exception:
            show_dim(None)
    # The taskbar can raise itself above other topmost windows.
    # Reassert the visible outline strips without activating them.
    if outline_area is not None and not webcam_dialog_moving():
        for window in outline_windows:
            hwnd = win32gui.GetAncestor(window.winfo_id(), win32con.GA_ROOT)
            if win32gui.IsWindowVisible(hwnd):
                win32gui.SetWindowPos(
                    hwnd, win32con.HWND_TOPMOST, 0, 0, 0, 0,
                    win32con.SWP_NOMOVE | win32con.SWP_NOSIZE |
                    win32con.SWP_NOACTIVATE | win32con.SWP_NOOWNERZORDER
                )
    if webcam_dialog_moving():
        ui_root.after(50, ui_tick)
        return
    update_previews()
    try:
        webcam_tick()
    except Exception as e:
        print("Webcam overlay:", e)
    ui_root.after(10 if webcam_wanted else 30, ui_tick)


# --------------------------------------------------
# AUDIO
# --------------------------------------------------

def recording_devices(p):
    # WASAPI exposes Windows capture endpoints without duplicate legacy APIs.
    host = p.get_host_api_info_by_type(pyaudio.paWASAPI)["index"]
    return [d for i in range(p.get_device_count())
            if (d := p.get_device_info_by_index(i))["hostApi"] == host
            and d["maxInputChannels"] > 0 and not d.get("isLoopbackDevice", False)]


def get_audio_device(p):

    try:
        return p.get_default_wasapi_loopback()

    except Exception as e:
        raise RuntimeError(
            "Could not find the default WASAPI loopback device.\n"
            "Check your Windows playback device.\n\n"
            + str(e)
        )


# --------------------------------------------------
# RECORDING
# --------------------------------------------------

def show_processing():
    global progress_window, progress_value
    if progress_window is not None: return
    win = progress_window = tk.Toplevel(ui_root)
    win.withdraw()
    win.title("Brilliant Screen Recorder")
    win.resizable(False, False)
    progress_value = tk.DoubleVar(win, 0)
    ttk.Label(win, text="Finalizing recording, please wait...").pack(padx=24, pady=(18, 8))
    ttk.Progressbar(win, variable=progress_value, maximum=100, length=scaled_indicator_diameter(300, *win32gui.GetCursorPos())).pack(padx=24, pady=8)
    label = ttk.Label(win, text="0%")
    label.pack()
    progress_value.trace_add("write", lambda *_: label.configure(text=f"{progress_value.get():.0f}%"))
    def cancel():
        if messagebox.askyesno("Discard recording", "Are you sure you wish to discard this recording?", default="no", parent=win):
            processing_cancel.set()
            button.configure(state="disabled")
    button = ttk.Button(win, text="Cancel", command=cancel)
    button.pack(pady=14)
    win.protocol("WM_DELETE_WINDOW", cancel)
    bind_dialog_keys(win, cancel)
    win.update_idletasks()
    center_dialog(win)
    raise_dialog(win)
    tray_icon.update_menu()


def report_progress(value):
    ui_queue.put(lambda: progress_value.set(value) if progress_window is not None else None)


def check_cancel():
    if processing_cancel.is_set(): raise InterruptedError("Recording discarded")


def close_processing():
    global progress_window, progress_value
    if progress_window is not None:
        progress_window.destroy()
    progress_window = progress_value = None


def recording_worker():

    global recording

    try:
        temp_dir = tempfile.mkdtemp(prefix="BrilliantScreenRecorder_", dir=additional['scratch'])
    except OSError as e:
        error=str(e)
        def failed_scratch():
            finish_recording_ui(False)
            messagebox.showerror("Recording error",error,parent=ui_root)
        ui_queue.put(failed_scratch); return

    cfg = media_settings.copy()
    if cfg["source"] == "Installed Windows codecs" and not shutil.which("ffmpeg"):
        cfg["intermediate"] = "Direct encoding"
        if cfg["audio"] != "none": cfg["audio"] = "pcm_s16le"
    cfg["additional"] = additional.copy()
    cfg["additional"]["fat32"] = cfg["additional"]["fat32"] or requires_fat32_split(cfg["additional"])
    cfg["stop_reason"] = None
    # FAT32 permits at most 4 GiB minus one byte per file. Reserve room
    # for buffered video, indexes and the final container metadata.
    split_limit = 4*1024**3 - 1
    split_reserve = 128*1024**2
    fps = cfg["fps"]
    video_file = os.path.join(temp_dir, "video.avi")
    audio_file = os.path.join(temp_dir, "audio.wav")

    capture_error = None
    timestamps = []
    last_frame = None
    written = 0
    writer = None
    audio_sources = []
    p = None

    try:

        area = {k: selected_area[k] for k in ("left", "top", "width", "height")}

        # Video dimensions must be even for MP4 encoding
        width = area["width"] - area["width"] % 2
        height = area["height"] - area["height"] % 2

        if width < 2 or height < 2:
            raise RuntimeError("Selected recording area is too small.")

        area["width"] = width
        area["height"] = height

        print(f"\nRecording: {width}x{height}")

        # Direct encoding by default; explicit intermediate modes remain available.
        mode = cfg["intermediate"]
        native = cfg["source"] == "Installed Windows codecs"
        cfg["direct"] = mode in ("Automatic", "Direct encoding")
        if cfg["direct"]:
            if native:
                writer = DirectVFWWriter(video_file, windows_codecs()[cfg["vfw"]], fps, width, height)
            else:
                video_file = os.path.join(temp_dir, "video." + cfg["container"])
                writer = DirectFFmpegWriter(video_file, cfg, width, height, os.path.join(temp_dir, "capture.log"))
        else:
            tag = {"Motion JPEG":"MJPG", "HuffYUV":"HFYU", "FFV1":"FFV1", "Uncompressed":"DIB "}[mode]
            if mode == "Uncompressed":
                writer = DirectFFmpegWriter(video_file, dict(cfg, video="rawvideo"), width, height, os.path.join(temp_dir, "capture.log"))
            else:
                writer = cv2.VideoWriter(video_file, cv2.VideoWriter_fourcc(*tag), fps, (width,height))

        if not writer.isOpened():
            raise RuntimeError("Could not initialize video recording.")

        if cfg["device"] == "None" and cfg["recording_device"] == "None":
            cfg["audio"] = "none"
        if cfg["audio"] != "none":
            p = pyaudio.PyAudio()
            devices = []
            if cfg["device"] != "None":
                devices.append(get_audio_device(p) if cfg["device"] == "Default playback device" else
                    next(d for d in p.get_loopback_device_info_generator() if d["name"] == cfg["device"]))
            if cfg["recording_device"] != "None":
                devices.append(p.get_device_info_by_index(p.get_host_api_info_by_type(pyaudio.paWASAPI)["defaultInputDevice"])
                    if cfg["recording_device"] == "Default recording device" else
                    next(d for d in recording_devices(p) if d["name"] == cfg["recording_device"]))
            cfg["audio_files"] = []
            for i, device in enumerate(devices):
                channels = max(1, int(device["maxInputChannels"]))
                sample_rate = int(device["defaultSampleRate"])
                path = audio_file if i == 0 else os.path.join(temp_dir, "microphone.wav")
                aw = wave.open(path, "wb")
                audio_sources.append((None, aw))
                aw.setnchannels(channels)
                aw.setsampwidth(2)
                aw.setframerate(sample_rate)
                # Each device follows the shared active recording clock.
                # WASAPI loopback may deliver no packets while playback is silent.
                def audio_callback(in_data, frame_count, time_info, status,
                                   aw=aw, rate=sample_rate, ch=channels):
                    with clock_lock:
                        if clock_start is None or paused.is_set() or stop_event.is_set():
                            return (None, pyaudio.paContinue)
                        elapsed = clock_elapsed + time.perf_counter() - clock_start
                    count = len(in_data) // (2 * ch)
                    position = aw.getnframes()
                    target = max(0, round(elapsed * rate) - count)
                    # Ignore small callback scheduling variations; fill real gaps.
                    tolerance = max(count * 2, round(rate * 0.05))
                    if target > position + tolerance:
                        gap = target - position
                        while gap:
                            n = min(gap, rate)
                            aw.writeframesraw(bytes(n * ch * 2))
                            gap -= n
                    elif position > target + tolerance:
                        skip = min(count, position - target)
                        in_data = in_data[skip * ch * 2:]
                    if in_data:
                        aw.writeframesraw(in_data)
                    return (None, pyaudio.paContinue)
                stream = p.open(format=pyaudio.paInt16, channels=channels, rate=sample_rate,
                    input=True, input_device_index=device["index"], frames_per_buffer=1024,
                    stream_callback=audio_callback, start=False)
                audio_sources[-1] = (stream, aw)
                cfg["audio_files"].append(path)
                print("Audio device:", device["name"])
            if isinstance(writer, DirectVFWWriter) and not shutil.which("ffmpeg"):
                cfg["sample_rate"] = cfg["sample_rate"] or audio_sources[0][1].getframerate()
                cfg["channels"] = cfg["channels"] or min(2, max(aw.getnchannels() for _, aw in audio_sources))
                writer.prepare_pcm(cfg["sample_rate"], cfg["channels"])
            start_clock()
            for stream, aw in audio_sources:
                stream.start_stream()

        print("Recording started. Close the selected window to test.")

        start_clock()
        # Screen capture
        with mss.MSS() as sct:

            frame_delay = 1.0 / fps

            while not stop_event.is_set():

                # Leave room for the final mux, audio and container metadata.
                sizes = [os.path.getsize(os.path.join(temp_dir,n)) for n in os.listdir(temp_dir)]
                total = sum(sizes)
                free = shutil.disk_usage(temp_dir).free
                if not disk_space_ok(cfg["additional"], total):
                    cfg['stop_reason'] = 'disk'
                    stop_recording(); break
                if cfg['additional']['fat32']:
                    # WAV sizes can lag behind the recording clock (silent loopback,
                    # buffered writes). Reserve the eventual PCM size as well.
                    duration = max(active_seconds(), written / fps) + 1.0
                    audio_bytes = 0
                    if audio_sources:
                        rates = [aw.getframerate() for _, aw in audio_sources]
                        channels = [aw.getnchannels() for _, aw in audio_sources]
                        raw_bytes = sum(int(duration*r*c*2) + 44
                                        for r,c in zip(rates, channels))
                        rate = cfg['sample_rate'] or max(rates + [48000])
                        ch = cfg['channels'] or max(channels + [2])
                        pcm_bytes = int(duration * rate * ch * 2)
                        encoded_bytes = int(duration * cfg['bitrate'] * 1000 / 8)
                        audio_bytes = max(raw_bytes, pcm_bytes, encoded_bytes)
                    video_bytes = os.path.getsize(video_file) if os.path.exists(video_file) else 0
                    # AVI indexes grow with frame count. Allow for both legacy
                    # and OpenDML index entries in addition to the fixed reserve.
                    index_bytes = (written + fps) * 32
                    estimate = max(total, video_bytes + audio_bytes) + index_bytes + split_reserve
                    if estimate >= split_limit:
                        cfg['stop_reason'] = 'fat32'
                        stop_recording(); break
                start = time.perf_counter()

                with frame_lock:
                    if not paused.is_set() and not stop_event.is_set():
                        stamp = active_seconds()
                        frame = np.array(sct.grab(area))
                        frame = cv2.cvtColor(frame, cv2.COLOR_BGRA2BGR)
                        render_mouse(frame, area)
                        slot = max(written, int(stamp * fps))
                        while written < slot:
                            writer.write(frame if native and cfg["direct"] else (last_frame if last_frame is not None else frame))
                            written += 1
                        writer.write(frame)
                        written += 1
                        last_frame = frame
                        timestamps.append(stamp)

                elapsed = time.perf_counter() - start

                time.sleep(max(0, frame_delay - elapsed))

        pause_clock()
        print("Finishing recording...")

    except Exception as e:

        capture_error = e
        print("\nRECORDING ERROR:", e)

    finally:

        diagnostic_start = time.perf_counter()
        duration_at_stop = active_seconds()
        target_at_stop = round(duration_at_stop * fps)
        print("\n--- Recording diagnostics ---", flush=True)
        print(f"Active duration: {duration_at_stop:.3f} s; requested FPS: {fps}", flush=True)
        print(f"Captured frames: {len(timestamps)}; submitted frames: {written}; target: {target_at_stop}", flush=True)
        print(f"Average capture FPS: {len(timestamps)/max(duration_at_stop,.001):.2f}; submitted FPS: {written/max(duration_at_stop,.001):.2f}", flush=True)
        print(f"Missing frames at capture-loop exit: {max(0,target_at_stop-written)}", flush=True)
        audio_start = time.perf_counter()
        for stream, aw in audio_sources:
            if stream is not None:
                try:
                    stream.stop_stream()
                    stream.close()
                except Exception:
                    pass
            try:
                if capture_error is None:
                    remaining = max(0, round(active_seconds() * aw.getframerate()) - aw.getnframes())
                    while remaining:
                        n = min(remaining, aw.getframerate())
                        aw.writeframesraw(bytes(n * aw.getnchannels() * 2))
                        remaining -= n
                aw.close()
            except OSError as e:
                capture_error = e

        print(f"Audio shutdown and padding: {time.perf_counter()-audio_start:.3f} s", flush=True)
        if writer:
            try:
                padding_start = time.perf_counter()
                before_padding = written
                if last_frame is not None and capture_error is None and cfg["stop_reason"] != "fat32":
                    target = round(active_seconds() * fps)
                    while written < target and not processing_cancel.is_set():
                        writer.write(last_frame)
                        written += 1
                print(f"Video padding: {written-before_padding} frames in {time.perf_counter()-padding_start:.3f} s", flush=True)
                if capture_error is None and timestamps and isinstance(writer, DirectVFWWriter) and writer.pcm_stream:
                    check_cancel()
                    append_native_pcm(video_file, cfg, written / fps, writer)
                    cfg["audio"] = "none"
            except Exception as e:
                capture_error = e
            finally:
                release_start = time.perf_counter()
                try: writer.release()
                except Exception as e: capture_error = e
                finally: print(f"Video encoder shutdown: {time.perf_counter()-release_start:.3f} s", flush=True)

        if p:
            p.terminate()

        paused.clear()
        print(f"Capture cleanup total: {time.perf_counter()-diagnostic_start:.3f} s", flush=True)

    try:
        check_cancel()
        if not timestamps and cfg['stop_reason'] == 'disk':
            shutil.rmtree(temp_dir, ignore_errors=True)
            def empty_disk():
                finish_recording_ui(False)
                messagebox.showwarning('Recording stopped', 'Not enough free disk space to start recording.', parent=ui_root)
            ui_queue.put(empty_disk); return
        if capture_error: raise capture_error
        if not timestamps: raise RuntimeError("No frames captured.")
        finalize_start = time.perf_counter()
        try:
            finalize_cache(video_file, audio_file, temp_dir, cfg, written / fps)
        finally:
            print(f"Final file processing: {time.perf_counter()-finalize_start:.3f} s", flush=True)
            print("--- End recording diagnostics ---", flush=True)
    except InterruptedError:
        shutil.rmtree(temp_dir, ignore_errors=True)
        ui_queue.put(finish_recording_ui)
    except Exception as e:
        print("Finalization error:", e, "Temporary recording:", temp_dir)
        error = str(e)
        def failed():
            finish_recording_ui(allow_exit=False)
            messagebox.showerror("Recording error", error + "\nTemporary recording: " + temp_dir, parent=ui_root)
        ui_queue.put(failed)


def normalize_timing(source, output, timestamps, duration, fps):
    # Resample actual capture timestamps to a constant-rate timeline offline.
    # Repeat the last available frame for missed capture slots, not during capture.
    cap = cv2.VideoCapture(source)
    writer = None
    try:
        ok, frame = cap.read()
        if not ok: raise RuntimeError("Cannot read captured frames.")
        h, w = frame.shape[:2]
        writer = cv2.VideoWriter(output, cv2.VideoWriter_fourcc(*"FFV1"), fps, (w, h))
        if not writer.isOpened(): raise RuntimeError("Cannot initialize timing correction.")
        index = 0
        total = max(1, round(duration * fps))
        for slot in range(total):
            target = slot / fps
            while index + 1 < len(timestamps) and timestamps[index + 1] <= target:
                ok, next_frame = cap.read()
                if not ok: raise RuntimeError("Intermediate recording ended unexpectedly.")
                frame = next_frame
                index += 1
            writer.write(frame)
        print(f"Timing corrected: {total} frames at {fps} FPS.")
    finally:
        cap.release()
        if writer is not None: writer.release()


def finish_recording_ui(allow_exit=True):
    global recording, processing, exit_pending
    close_processing()
    recording = processing = False
    tray_icon.update_menu()
    show_outline(selected_area, "#FF0000")
    if exit_pending:
        if allow_exit:
            complete_exit()
        else:
            exit_pending = False


# --------------------------------------------------
# SAVE MP4
# --------------------------------------------------

def append_native_pcm(video_file, cfg, duration, writer=None):
    dll = ctypes.WinDLL('avifil32')
    P = ctypes.c_void_p; L = wintypes.LONG
    signatures = {'AVIFileOpenW':[ctypes.POINTER(P),wintypes.LPCWSTR,wintypes.UINT,P],
                  'AVIFileCreateStreamW':[P,ctypes.POINTER(P),ctypes.POINTER(AVIStreamInfo)],
                  'AVIStreamSetFormat':[P,L,P,L], 'AVIStreamWrite':[P,L,L,P,L,wintypes.DWORD,P,P],
                  'AVIStreamRelease':[P], 'AVIFileRelease':[P]}
    for name,args in signatures.items():
        fn=getattr(dll,name); fn.argtypes=args; fn.restype=L
    def check(code):
        if code: raise RuntimeError(f'Native PCM AVI error 0x{code & 0xffffffff:08X}')
    files=[]; file=P(); stream=P()
    if writer is None: dll.AVIFileInit()
    try:
        for path in cfg['audio_files']: files.append(wave.open(path,'rb'))
        rate=cfg['sample_rate'] or files[0].getframerate()
        channels=cfg['channels'] or min(2,max(f.getnchannels() for f in files))
        gains=[cfg[k]/100 for k,d in [('playback_volume','device'),('recording_volume','recording_device')] if cfg[d]!='None']
        block=channels*2
        if writer is not None:
            stream = writer.pcm_stream
        else:
            check(dll.AVIFileOpenW(ctypes.byref(file),video_file,2,None))
            info=AVIStreamInfo(); info.fccType=fcc('auds'); info.dwScale=block; info.dwRate=rate*block; info.dwSampleSize=block; info.dwQuality=0xffffffff; info.dwSuggestedBufferSize=rate*block
            check(dll.AVIFileCreateStreamW(file,ctypes.byref(stream),ctypes.byref(info)))
            import struct
            fmt=ctypes.create_string_buffer(struct.pack('<HHIIHHH',1,channels,rate,rate*block,block,16,0))
            check(dll.AVIStreamSetFormat(stream,0,fmt,18))
        total=round(duration*rate)
        for start in range(0,total,rate):
            check_cancel(); n=min(rate,total-start); mix=np.zeros((n,channels),dtype=np.float64)
            for f,gain in zip(files,gains):
                indices=np.arange(start,start+n,dtype=np.float64)*f.getframerate()/rate
                first=min(int(indices[0]),f.getnframes()); end=min(int(indices[-1])+2,f.getnframes())
                f.setpos(first); data=np.frombuffer(f.readframes(max(0,end-first)),dtype='<i2').reshape(-1,f.getnchannels())
                if not len(data): continue
                if channels==1: data=data.mean(axis=1,keepdims=True)
                elif data.shape[1]==1: data=np.repeat(data,2,axis=1)
                for c in range(channels): mix[:,c]+=gain*np.interp(indices-first,np.arange(len(data)),data[:,c],left=0,right=0)
            pcm=np.ascontiguousarray(np.clip(np.rint(mix),-32768,32767).astype('<i2'))
            code = dll.AVIStreamWrite(stream,start,n,pcm.ctypes.data,pcm.nbytes,0,None,None)
            if code: raise RuntimeError(f'Native PCM AVIStreamWrite at sample {start}: 0x{code & 0xffffffff:08X}')
            report_progress(min(99,100*(start+n)/max(1,total)))
    finally:
        if writer is None:
            if stream: dll.AVIStreamRelease(stream)
            if file: dll.AVIFileRelease(file)
            dll.AVIFileExit()
        for f in files: f.close()


def finalize_cache(video_file, audio_file, temp_dir, cfg, duration):
    native_mode = cfg["source"] == "Installed Windows codecs"
    if native_mode:
        cfg["container"] = "avi"
    if native_mode and not cfg.get("direct"):
        native_file = os.path.join(temp_dir, "native.avi")
        encode_vfw(video_file, native_file, windows_codecs()[cfg["vfw"]], cfg["fps"], duration)
        video_file = native_file
    check_cancel()
    output = os.path.join(temp_dir, "final." + cfg["container"])
    if native_mode and not shutil.which("ffmpeg") and cfg["audio"] != "none":
        append_native_pcm(video_file, cfg, duration)
        cfg["audio"] = "none"
    if native_mode and cfg["audio"] == "none":
        os.replace(video_file, output)
        report_progress(100)
        ui_queue.put(lambda: save_cached(output, temp_dir, cfg))
        return
    command = ["ffmpeg", "-y", "-i", video_file]
    if cfg["audio"] != "none":
        paths = cfg.get("audio_files", [audio_file])
        for path in paths: command += ["-i", path]
        gains = []
        if cfg["device"] != "None": gains.append(cfg["playback_volume"] / 100)
        if cfg["recording_device"] != "None": gains.append(cfg["recording_volume"] / 100)
        if len(paths) == 2:
            graph = (f"[1:a]aresample=48000,aformat=channel_layouts=stereo,volume={gains[0]}[a];"
                     f"[2:a]aresample=48000,aformat=channel_layouts=stereo,volume={gains[1]}[b];"
                     "[a][b]amix=inputs=2:duration=longest[mix]")
            command += ["-filter_complex", graph, "-map", "0:v:0", "-map", "[mix]"]
        elif gains and gains[0] != 1:
            command += ["-af", f"volume={gains[0]}"]
    command += ["-c:v", "copy" if native_mode or cfg.get("direct") else cfg["video"]]
    if not native_mode and not cfg.get("direct") and cfg["video"] in ("libx264", "libx265"):
        command += ["-preset", cfg["preset"], "-crf", str(cfg["crf"]), "-pix_fmt", "yuv420p"]
    if cfg["audio"] == "none":
        command += ["-an"]
    else:
        command += ["-c:a", cfg["audio"]]
        if not cfg["audio"].startswith("pcm_") and cfg["audio"] not in ("flac", "alac", "wavpack"):
            command += ["-b:a", str(cfg["bitrate"]) + "k"]
        if cfg["sample_rate"]: command += ["-ar", str(cfg["sample_rate"])]
        if cfg["channels"]: command += ["-ac", str(cfg["channels"])]
    command += ["-progress", "pipe:1", "-nostats", output]

    mux_start = time.perf_counter()
    first_progress = True
    print("Starting FFmpeg finalization...", flush=True)
    with open(os.path.join(temp_dir, "ffmpeg.log"), "w+") as log:
        proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=log, text=True, creationflags=0x08000000)
        def watch():
            while proc.poll() is None:
                if processing_cancel.wait(.1):
                    proc.terminate(); return
        watcher = threading.Thread(target=watch, daemon=True); watcher.start()
        for line in proc.stdout:
            if line.startswith("out_time_us="):
                try:
                    fraction = min(1, max(0, int(line.split("=")[1]) / 1000000 / max(duration,.001)))
                    if first_progress and fraction > 0:
                        print(f"First positive FFmpeg progress: {time.perf_counter()-mux_start:.3f} s", flush=True)
                        first_progress = False
                    report_progress(min(99, (70 + 30*fraction) if native_mode and not cfg.get("direct") else 100*fraction))
                except ValueError: pass
        code = proc.wait(); watcher.join(); proc.stdout.close()
        print(f"FFmpeg finalization: {time.perf_counter()-mux_start:.3f} s", flush=True)
        check_cancel()
        if code:
            log.seek(0); raise RuntimeError(log.read()[-2000:])
    report_progress(100)
    ui_queue.put(lambda: save_cached(output, temp_dir, cfg))


def save_cached(cache, temp_dir, cfg):
    close_processing()
    if processing_cancel.is_set():
        shutil.rmtree(temp_dir, ignore_errors=True); finish_recording_ui(); return
    save_failed = False
    options = cfg.get('additional', additional)
    reason = cfg.get('stop_reason')
    restart = reason == 'fat32' and not exit_pending
    owner = tk.Toplevel(ui_root)
    owner.geometry("1x1+0+0"); owner.attributes("-alpha", 0)
    raise_dialog(owner); owner.update()
    try:
        if reason == 'disk':
            messagebox.showwarning("Recording stopped", "Recording had to stop due to lack of disk space.", parent=owner)
        elif reason == 'fat32' and not options['auto']:
            limit_message = "The recording file size has reached 4GB - you'll be now prompt to save it. The recording will continue automatically on a new file after saving."
            messagebox.showwarning("Recording stopped", limit_message + "\n\n*If you don't want to see this prompt, please set an auto save location in Advanced settings.", parent=owner)
        folder = options['destination'] if options['auto'] else prompt_save_folder(options)
        os.makedirs(folder, exist_ok=True)
        while True:
            suggested = next_capture(folder, cfg['container'])
            output = suggested if options['auto'] else filedialog.asksaveasfilename(parent=owner, title="Save recording", defaultextension="."+cfg["container"], filetypes=[("Video", "*."+cfg["container"])], initialdir=folder, initialfile=os.path.basename(suggested))
            if output:
                if is_fat32_volume(os.path.dirname(output)) and os.path.getsize(cache) >= 4*1024**3:
                    messagebox.showwarning("File too large", "This recording exceeds the FAT32 file size limit. Please choose another volume.", parent=owner)
                    if options['auto']:
                        raise RuntimeError("Recording exceeds FAT32 file size limit.")
                    continue
                try:
                    os.replace(cache, output)
                except OSError:
                    shutil.copy2(cache, output); os.remove(cache)
                if not options['auto']:
                    additional['last_save_folder'] = os.path.normpath(os.path.dirname(os.path.abspath(output)))
                    try:
                        save_additional()
                    except OSError as e:
                        print("Could not remember save location:", e)
                print("Saved:", output)
                shutil.rmtree(temp_dir, ignore_errors=True)
                break
            if messagebox.askyesno("Discard recording", "Are you sure you wish to discard this recording?", default="no", parent=owner):
                shutil.rmtree(temp_dir, ignore_errors=True); break
    except Exception as e:
        save_failed = True
        messagebox.showerror("Save error", str(e)+"\nTemporary recording: "+temp_dir, parent=owner)
    finally:
        owner.destroy(); finish_recording_ui(allow_exit=not save_failed)
        if restart and not save_failed and not exit_pending:
            begin_recording()


# --------------------------------------------------
# RECORDING CONTROLS
# --------------------------------------------------

def start_recording():
    ui_queue.put(begin_recording)


def begin_recording():

    global recording, record_thread, clock_start, clock_elapsed

    if not application_enabled: return
    if processing: return
    if recording:
        if paused.is_set() and not stop_event.is_set():
            hide_previews()
            show_outline(None)
            ctypes.windll.dwmapi.DwmFlush()
            clear_clicks()
            paused.clear()
            start_clock()
            if tray_icon: tray_icon.update_menu()
            print("Recording resumed.")
        return
    if selecting:
        return

    if not selected_area:
        return

    if not (shutil.which("ffmpeg") or refresh_ffmpeg_path()):
        if media_settings['source'] != 'Installed Windows codecs':
            if not require_ffmpeg(): use_avi_defaults()
        if not shutil.which('ffmpeg') and not media_settings['vfw']:
            media_settings['vfw'] = default_avi_codec(); save_media()
        if not shutil.which('ffmpeg') and not media_settings['vfw']:
            messagebox.showerror('Recording error', 'No Windows AVI codec is available.', parent=ui_root); return
    try:
        validate_storage_paths()
        os.makedirs(additional["scratch"], exist_ok=True)
        if not disk_space_ok(additional, 0):
            messagebox.showwarning('Recording error', 'Not enough free disk space to start recording.', parent=ui_root); return
    except OSError as e:
        messagebox.showerror('Recording error', str(e), parent=ui_root); return
    clear_clicks()
    recording = True
    hide_previews()
    show_outline(None)
    ctypes.windll.dwmapi.DwmFlush()
    paused.clear()
    processing_cancel.clear()
    stop_event.clear()
    tray_icon.update_menu()
    with clock_lock:
        clock_start = None
        clock_elapsed = 0.0

    record_thread = threading.Thread(
        target=recording_worker,
        daemon=True
    )

    record_thread.start()


def toggle_pause():
    ui_queue.put(toggle_pause_ui)


def toggle_pause_ui():
    if not recording or processing or stop_event.is_set():
        return

    if not paused.is_set():
        paused.set()
        pause_clock()
        clear_clicks()
        with frame_lock:
            show_outline(selected_area, "#FFFF00")
        if tray_icon: tray_icon.update_menu()
        print("Recording paused.")


def stop_recording():
    global processing
    if recording and not processing and not stop_event.is_set():
        processing = True
        processing_cancel.clear()
        ui_queue.put(show_processing)
        stop_event.set()
        pause_clock()
        ui_queue.put(lambda: show_outline(None))
        print("Stopping recording...")


# --------------------------------------------------
# TRAY ICON
# --------------------------------------------------

def create_tray_image(state="solid"):
    image = Image.new("RGB", (64, 64), (35, 35, 35))
    draw = ImageDraw.Draw(image)
    draw.rounded_rectangle((9, 9, 55, 55), radius=9, fill=(55, 55, 55))
    red = (230, 45, 45)
    if state == "paused":
        draw.rectangle((20, 19, 28, 45), fill=(255, 220, 0))
        draw.rectangle((36, 19, 44, 45), fill=(255, 220, 0))
    elif state == "outline":
        draw.ellipse((19, 19, 45, 45), fill=(35, 35, 35), outline=red, width=6)
    else:
        draw.ellipse((19, 19, 45, 45), fill=red)
    if state == "disabled":
        image = image.convert("L").convert("RGB")
    return image


tray_images = {}
tray_visual_state = None
tray_blink_start = None


def update_tray_visual():
    global tray_visual_state, tray_blink_start
    if tray_icon is None or not tray_icon.visible:
        return
    now = time.monotonic()
    if not application_enabled:
        state = "disabled"
        tray_blink_start = None
    elif recording and not processing and not stop_event.is_set():
        if paused.is_set():
            state = "paused"
            tray_blink_start = None
        else:
            if tray_blink_start is None:
                tray_blink_start = now
            state = "solid" if int((now-tray_blink_start)/0.5) % 2 == 0 else "outline"
    else:
        state = "outline"
        tray_blink_start = None
    if state != tray_visual_state:
        tray_icon.icon = tray_images[state]
        tray_visual_state = state



def exit_program(icon, item):
    ui_queue.put(request_exit)


def request_exit():
    global exit_pending
    if exit_pending:
        return
    exit_pending = True
    if recording or processing:
        if not processing:
            stop_recording()
        return
    complete_exit()


def complete_exit():
    tray_icon.stop()
    ui_root.quit()


def print_startup():
    print("Brilliant Screen Recorder running in the system tray.")
    print("Ctrl+Shift+W = Select an area to record")
    print("Ctrl+Shift+F = Select full screen to record")
    print("Ctrl+Shift+R = Start / Resume")
    print("Ctrl+Shift+P = Pause")
    print("Ctrl+Shift+S = Stop")



# Webcam overlay: per-pixel alpha via a native layered window.
from PIL import ImageTk
webcam_path = os.path.join(os.path.dirname(settings_path), 'webcam.json')
webcam_cfg = dict(device=0, device_name="", device_version=0, enabled=False, size=100, mask='', mask_show=False, decoration_show=False, mask_scale=100, mx=0.5, my=0.5,
                  monitor="", position=3, left=25, top=25, right=25, bottom=100, fade=750, decoration='', decoration_scale=100, dx=.5, dy=.5, snapped=True, tie=True, offset_version=0, zoom=100, pan_x=.5, pan_y=.5, hover_color="#FFFF00")
try:
    with open(webcam_path, encoding='utf-8') as f:
        saved_webcam = json.load(f)
        webcam_cfg.update({k:v for k,v in saved_webcam.items() if k in webcam_cfg})
        for layer in ('mask', 'decoration'):
            if layer+'_show' not in saved_webcam:
                webcam_cfg[layer+'_show'] = bool(webcam_cfg[layer])
except (OSError, ValueError):
    pass
for layer in ('mask', 'decoration'):
    if webcam_cfg[layer]:
        webcam_cfg[layer] = os.path.normpath(webcam_cfg[layer])
if not webcam_cfg['device_version']:
    webcam_cfg.update(device=0, device_name='', device_version=1)
if not webcam_cfg['offset_version']:
    webcam_cfg.update(left=25, top=25, right=25, bottom=100, offset_version=1)
webcam_cfg['decoration_scale'] = max(1, min(100, webcam_cfg['decoration_scale']))
webcam_cfg['mask_scale'] = max(1, min(100, webcam_cfg['mask_scale']))
webcam_cfg['fade'] = max(0, min(1000, webcam_cfg['fade']))
webcam_dialog = None
webcam_hwnd = None
webcam_full = False
import sys

def load_webcam_reference():
    directory = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, 'frozen', False) else __file__))
    path = os.path.join(directory, 'Assets', 'Webcam_reference.png')
    try:
        with Image.open(path) as image:
            return cv2.cvtColor(np.asarray(image.convert('RGB')), cv2.COLOR_RGB2BGR)
    except (OSError, ValueError):
        frame = np.zeros((1080, 1920, 3), dtype=np.uint8)
        text = 'Please select a video device'
        font = cv2.FONT_HERSHEY_SIMPLEX
        (w, h), _ = cv2.getTextSize(text, font, 2, 3)
        cv2.putText(frame, text, ((1920-w)//2, (1080+h)//2), font, 2, (255,255,255), 3, cv2.LINE_AA)
        return frame

webcam_placeholder = load_webcam_reference()
webcam_frame = None
webcam_optical_factor = 1.0
webcam_zoom_cache = (None, None, None)
webcam_stop = threading.Event()
webcam_wanted = False
webcam_alpha = 0.0
webcam_last = time.monotonic()
webcam_rect = None
webcam_transition = None
webcam_display_mode = False
webcam_display_position = None
webcam_drag = None
webcam_drag_pair = None
webcam_mapping = None
webcam_render_key = None
webcam_render_frame = None
webcam_mask_cache = (None, None)
webcam_status = 'Camera inactive'
webcam_vars = {}

def webcam_save():
    os.makedirs(os.path.dirname(webcam_path), exist_ok=True)
    with open(webcam_path, 'w', encoding='utf-8') as f:
        json.dump(webcam_cfg, f, indent=2)

def webcam_capture():
    global webcam_frame, webcam_status, webcam_optical_factor
    cap = None
    current = None
    base_zoom = 0.0
    applied = None
    try:
        while not webcam_stop.is_set():
            device = webcam_cfg['device'] - 1 if webcam_wanted and webcam_cfg['device'] > 0 else None
            if device != current:
                if cap is not None: cap.release()
                cap = None
                webcam_frame = None
                current = device
                applied = None
                webcam_optical_factor = 1.0
                if device is not None:
                    cap = cv2.VideoCapture(device, cv2.CAP_DSHOW)
                    if cap.isOpened():
                        # Request a high-quality, high-throughput camera mode.
                        cap.set(cv2.CAP_PROP_FOURCC, cv2.VideoWriter_fourcc(*'MJPG'))
                        cap.set(cv2.CAP_PROP_FRAME_WIDTH, 1920)
                        cap.set(cv2.CAP_PROP_FRAME_HEIGHT, 1080)
                        cap.set(cv2.CAP_PROP_FPS, 30)
                        base_zoom = cap.get(cv2.CAP_PROP_ZOOM)
                    webcam_status = 'Camera ready' if cap.isOpened() else 'Unable to open camera'
            if cap is not None and cap.isOpened():
                zoom = webcam_cfg['zoom']
                # Off-centre framing uses a digital crop so panning remains possible.
                centered = abs(webcam_cfg['pan_x']-.5)<.001 and abs(webcam_cfg['pan_y']-.5)<.001
                requested = zoom if centered else 100
                if applied != requested:
                    applied = requested
                    if base_zoom > 0:
                        try:
                            cap.set(cv2.CAP_PROP_ZOOM, base_zoom*requested/100)
                            actual = cap.get(cv2.CAP_PROP_ZOOM)
                            webcam_optical_factor = max(1.0, actual/base_zoom)
                        except Exception:
                            webcam_optical_factor = 1.0
                ok, frame = cap.read()
                if ok: webcam_frame = frame
                else: webcam_frame = None; webcam_status = 'Unable to read camera'; time.sleep(.1)
            else: webcam_stop.wait(.15)
    finally:
        if cap is not None: cap.release()

def image_revision(path):
    try:
        st = os.stat(path)
        return (st.st_mtime_ns, st.st_size)
    except OSError:
        return None

def webcam_layer_visible(layer):
    return bool(webcam_cfg[layer] and webcam_cfg[layer+'_show'])

def webcam_mask(frame_size, include_hidden=False):
    global webcam_mask_cache
    if not include_hidden and not webcam_layer_visible('mask'): return None
    path = webcam_cfg['mask']
    key = (path, webcam_cfg['mask_scale'], frame_size, image_revision(path))
    if key != webcam_mask_cache[0]:
        mask = None
        if path:
            try:
                im = Image.open(path).convert('RGBA')
                scale = min(1, frame_size[0]/im.width, frame_size[1]/im.height) * webcam_cfg['mask_scale']/100
                im = im.resize((max(1,round(im.width*scale)),max(1,round(im.height*scale))), Image.Resampling.LANCZOS)
                a = np.asarray(im, dtype=np.float32)
                lum = np.mean(a[:,:,:3], axis=2)/255
                opacity = a[:,:,3]/255
                video = opacity*lum
                # Opaque black is a cutout; translucent dark pixels are shadows.
                shadow = opacity*(1-lum)*(opacity < 1)
                mask = (Image.fromarray(np.uint8(np.rint(video*255))), Image.fromarray(np.uint8(np.rint(shadow*255))))
            except Exception: pass
        webcam_mask_cache = (key, mask)
    return webcam_mask_cache[1]

webcam_decoration_cache = (None, None)

def webcam_mask_box(size, include_hidden=False):
    w,h=size
    mask=webcam_mask(size, include_hidden)
    if mask is None: return (0,0,w,h)
    mw,mh=mask[0].size
    x=max(0,min(w-mw,round(webcam_cfg['mx']*w-mw/2)))
    y=max(0,min(h-mh,round(webcam_cfg['my']*h-mh/2)))
    return x,y,x+mw,y+mh

def webcam_decoration(size):
    global webcam_decoration_cache
    if not webcam_layer_visible('decoration'): return None
    key=(webcam_cfg['decoration'],webcam_cfg['decoration_scale'],size[0],size[1],image_revision(webcam_cfg['decoration']))
    if key != webcam_decoration_cache[0]:
        im=None
        if key[0]:
            try:
                with Image.open(key[0]) as src: im=src.convert('RGBA')
                scale=min(1,key[2]/im.width,key[3]/im.height)*key[1]/100
                im=im.resize((max(1,round(im.width*scale)),max(1,round(im.height*scale))),Image.Resampling.LANCZOS)
            except Exception: im=None
        webcam_decoration_cache=(key,im)
    im=webcam_decoration_cache[1]
    if im is None: return None
    if webcam_cfg['snapped']:
        box=webcam_mask_box(size, include_hidden=True)
        cx,cy=(box[0]+box[2])/2,(box[1]+box[3])/2
    else:
        cx,cy=webcam_cfg['dx']*size[0],webcam_cfg['dy']*size[1]
    return im,max(0,min(size[0]-im.width,round(cx-im.width/2))),max(0,min(size[1]-im.height,round(cy-im.height/2)))

# Keep the desktop coordinate system fixed during independent mask resizing.
webcam_resize_anchor = None

def webcam_anchor_signature(size):
    return (size, *(webcam_cfg[k] for k in ('mask','mask_show','decoration','decoration_show','mx','my','dx','dy','snapped','tie','size','position','monitor','left','right','top','bottom','device')))

def webcam_decoration_anchor(size):
    global webcam_resize_anchor
    if webcam_resize_anchor is not None:
        signature, box = webcam_resize_anchor
        if signature == webcam_anchor_signature(size):
            return box
        webcam_resize_anchor = None
    return None

def webcam_crop(size):
    return webcam_mask_box(size)

# Cache the undecorated composite for both views of the same camera frame.
webcam_composite_cache = (None, None, None)

def webcam_image(frame, full=False, expanded=False, include_decoration=True):
    global webcam_composite_cache
    key = (full, webcam_cfg['mask_show'], webcam_cfg['mask'],
           webcam_cfg['mask_scale'], webcam_cfg['mx'], webcam_cfg['my'],
           image_revision(webcam_cfg['mask']))
    cached_frame, cached_key, cached_image = webcam_composite_cache
    if frame is cached_frame and key == cached_key:
        im = cached_image
    else:
        im = Image.fromarray(cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)).convert('RGBA')
        mask = None if full else webcam_mask(im.size)
        if mask is not None:
            video, shadow = mask
            x = max(0, min(im.width-video.width, round(webcam_cfg['mx']*im.width-video.width/2)))
            y = max(0, min(im.height-video.height, round(webcam_cfg['my']*im.height-video.height/2)))
            alpha = Image.new('L', im.size)
            alpha.paste(video, (x,y))
            shade = Image.new('L', im.size)
            shade.paste(shadow, (x,y))
            im.putalpha(alpha)
            base = Image.new('RGBA', im.size, (0,0,0,0))
            base.putalpha(shade)
            im = Image.alpha_composite(base, im)
        webcam_composite_cache = (frame, key, im)
    if not full and include_decoration:
        d=webcam_decoration(im.size)
        if d:
            art,x,y=d
            im = im.copy()
            im.alpha_composite(art,(x,y))
    return im.copy() if im is webcam_composite_cache[2] else im

def webcam_position(n):
    global webcam_full
    if not application_enabled: return
    webcam_full = False
    webcam_cfg['position'] = n
    if 'position' in webcam_vars: webcam_vars['position'].set(n)
    webcam_save()

def webcam_toggle_full():
    global webcam_full
    webcam_full = not webcam_full

def webcam_escape():
    global webcam_full
    if webcam_full: webcam_full = False
    else: finish_selection(False)

def webcam_hit_layer(x, y, size):
    w,h=size
    if not (0<=x<w and 0<=y<h): return None
    d=webcam_decoration(size)
    if d:
        art,ax,ay=d
        if 0<=x-ax<art.width and 0<=y-ay<art.height:
            return 'decoration'
    mask=webcam_mask(size)
    if mask:
        box=webcam_mask_box(size)
        if box[0]<=x<box[2] and box[1]<=y<box[3]:
            return 'mask'
    return 'webcam'

def webcam_begin_drag(px,py,ox,oy,sx,sy,fw,fh):
    global webcam_drag, webcam_drag_pair
    x=(px-ox)/sx; y=(py-oy)/sy
    d=webcam_decoration((fw,fh)); box=webcam_mask_box((fw,fh))
    kind=webcam_hit_layer(x,y,(fw,fh))
    if kind=='decoration':
        cx=d[1]+d[0].width/2; cy=d[2]+d[0].height/2
    elif kind=='mask':
        cx=(box[0]+box[2])/2; cy=(box[1]+box[3])/2
    else: return False
    webcam_drag_pair=(box,d) if webcam_cfg['tie'] and d and webcam_layer_visible('mask') else None
    webcam_drag=(kind,px,py,cx,cy,sx,sy,fw,fh,False)
    return True

def webcam_move_drag(x,y):
    global webcam_drag
    if not webcam_drag: return
    kind,px,py,cx,cy,sx,sy,fw,fh,moved=webcam_drag
    if not moved and max(abs(x-px),abs(y-py))<4: return
    webcam_drag=(*webcam_drag[:-1],True)
    nx=cx+(x-px)/sx; ny=cy+(y-py)/sy
    if webcam_drag_pair:
        mb, art=webcam_drag_pair
        im, ax, ay=art
        dx=max(-min(mb[0],ax),min(fw-max(mb[2],ax+im.width),(x-px)/sx))
        dy=max(-min(mb[1],ay),min(fh-max(mb[3],ay+im.height),(y-py)/sy))
        webcam_cfg.update(mx=((mb[0]+mb[2])/2+dx)/fw,my=((mb[1]+mb[3])/2+dy)/fh,dx=(ax+im.width/2+dx)/fw,dy=(ay+im.height/2+dy)/fh,snapped=False)
    elif kind=='decoration':
        box=webcam_mask_box((fw,fh))
        d=webcam_decoration((fw,fh))
        if d:
            hx=d[0].width/2; hy=d[0].height/2
            nx=max(hx,min(fw-hx,nx)); ny=max(hy,min(fh-hy,ny))
            webcam_cfg.update(dx=nx/fw,dy=ny/fh,snapped=bool(webcam_cfg['mask']) and abs(nx-(box[0]+box[2])/2)*sx<20 and abs(ny-(box[1]+box[3])/2)*sy<20)
    else:
        box=webcam_mask_box((fw,fh))
        if webcam_cfg['snapped']:
            d=webcam_decoration((fw,fh))
            if d: webcam_cfg.update(dx=(d[1]+d[0].width/2)/fw,dy=(d[2]+d[0].height/2)/fh,snapped=False)
        hx=(box[2]-box[0])/2; hy=(box[3]-box[1])/2
        nx=max(hx,min(fw-hx,nx)); ny=max(hy,min(fh-hy,ny))
        d=webcam_decoration((fw,fh))
        if d:
            dcx=d[1]+d[0].width/2; dcy=d[2]+d[0].height/2
            if hx<=dcx<=fw-hx and hy<=dcy<=fh-hy and abs(nx-dcx)*sx<20 and abs(ny-dcy)*sy<20:
                nx,ny=dcx,dcy
        webcam_cfg.update(mx=nx/fw,my=ny/fh)
    return

def webcam_end_drag():
    global webcam_drag, webcam_drag_pair
    moved=webcam_drag and webcam_drag[-1]
    webcam_drag=None; webcam_drag_pair=None
    if moved: webcam_save()

webcam_menu_open = False
webcam_fade_windows = []
webcam_outgoing = {}
webcam_last_surface = None
webcam_last_surface_alpha = 0.0
webcam_reset_full_on_hide = False

def webcam_hide():
    global webcam_reset_full_on_hide, webcam_last
    # TrackPopupMenu blocks the UI timer; do not count menu dwell as fade time.
    webcam_last = time.monotonic()
    webcam_reset_full_on_hide = True
    webcam_cfg['enabled'] = False
    if 'enabled' in webcam_vars: webcam_vars['enabled'].set(False)
    webcam_save()
    if tray_icon: tray_icon.update_menu()

def webcam_toggle_overlay():
    if not application_enabled: return
    if webcam_cfg['enabled']:
        webcam_hide()
    else:
        webcam_cfg['enabled'] = True
        if 'enabled' in webcam_vars: webcam_vars['enabled'].set(True)
        webcam_save()
    if tray_icon: tray_icon.update_menu()

def webcam_context_menu(hwnd):
    global webcam_menu_open
    webcam_menu_open = True
    menu = win32gui.CreatePopupMenu()
    try:
        if not webcam_full:
            positions = win32gui.CreatePopupMenu()
            win32gui.AppendMenu(menu, win32con.MF_POPUP, positions, 'Overlay position')
            for n, label in ((1, 'Bottom left'), (2, 'Bottom center'), (3, 'Bottom right'),
                             (4, 'Middle left'), (5, 'Center'), (6, 'Middle right'),
                             (7, 'Top left'), (8, 'Top center'), (9, 'Top right')):
                flags = win32con.MF_CHECKED if webcam_cfg['position'] == n else 0
                win32gui.AppendMenu(positions, flags, 100+n, f'{label}\tCtrl+Shift+{n}')
        win32gui.AppendMenu(menu, 0, 1, 'Hide overlay')
        win32gui.AppendMenu(menu, 0, 3, 'Exit full screen\tESC' if webcam_full else 'Enter full screen')
        win32gui.AppendMenu(menu, 0, 2, 'Webcam overlay settings...')
        x,y = win32gui.GetCursorPos()
        win32gui.SetForegroundWindow(hwnd)
        cmd = win32gui.TrackPopupMenu(menu, 0x100 | 0x80 | 2, x,y,0,hwnd,None)
        if cmd == 1: ui_queue.put(webcam_hide)
        elif cmd == 2: ui_queue.put(open_webcam_settings)
        elif cmd == 3: ui_queue.put(webcam_toggle_full)
        elif 101 <= cmd <= 109: ui_queue.put(lambda n=cmd-100: webcam_position(n))
        win32gui.PostMessage(hwnd, 0, 0, 0)
    finally:
        win32gui.DestroyMenu(menu)
        webcam_menu_open = False

def webcam_proc(hwnd, msg, wp, lp):
    if msg == win32con.WM_SETCURSOR and (lp & 0xffff) == win32con.HTCLIENT:
        win32gui.SetCursor(win32gui.LoadCursor(0, win32con.IDC_ARROW))
        return 1
    if msg == win32con.WM_RBUTTONUP:
        webcam_context_menu(hwnd); return 0
    if msg == win32con.WM_MOUSEACTIVATE: return 3
    if msg == win32con.WM_LBUTTONDBLCLK:
        webcam_toggle_full(); return 0
    if msg in (win32con.WM_LBUTTONDOWN, win32con.WM_MBUTTONDOWN):
        try:
            # Clear the focused child control without activating or raising
            # the overlay. The dialog stays above it throughout the click.
            import win32process
            fg = win32gui.GetForegroundWindow()
            if fg and fg != hwnd and win32process.GetWindowThreadProcessId(fg)[1] == os.getpid():
                win32gui.SetFocus(fg)
        except Exception:
            pass
        return 0
    if msg in (win32con.WM_LBUTTONUP, win32con.WM_MBUTTONUP):
        return 0
    return win32gui.DefWindowProc(hwnd,msg,wp,lp)

def webcam_window():
    global webcam_hwnd
    if webcam_hwnd is None:
        wc = win32gui.WNDCLASS()
        wc.hInstance = win32api.GetModuleHandle(None)
        wc.lpszClassName = 'BrilliantScreenRecorderWebcamOverlay'
        wc.style = win32con.CS_DBLCLKS
        wc.lpfnWndProc = webcam_proc
        wc.hCursor = win32gui.LoadCursor(0, win32con.IDC_ARROW)
        win32gui.RegisterClass(wc)
        webcam_hwnd = win32gui.CreateWindowEx(0x08080088, wc.lpszClassName, '', win32con.WS_POPUP, 0,0,1,1,0,0,wc.hInstance,None)
        webcam_install_zorder_hooks()
    return webcam_hwnd

def webcam_shell_active():
    try:
        fg = win32gui.GetForegroundWindow()
        shell_classes = ('Shell_TrayWnd', 'Shell_SecondaryTrayWnd',
                         'NotifyIconOverflowWindow', 'TopLevelWindowForOverflowXamlIsland')
        if fg and win32gui.GetClassName(fg) in shell_classes + ('#32768',):
            return True
        class GUIINFO(ctypes.Structure):
            _fields_=[('cbSize',wintypes.DWORD),('flags',wintypes.DWORD)]+[(k,wintypes.HWND) for k in ('active','focus','capture','menu','move','caret')]+[('rect',wintypes.RECT)]
        info=GUIINFO(); info.cbSize=ctypes.sizeof(info)
        if ctypes.windll.user32.GetGUIThreadInfo(0,ctypes.byref(info)):
            if info.flags & 0x1c:
                return True
            for h in (info.active, info.focus):
                if h:
                    root = win32gui.GetAncestor(h, 2)
                    if root and win32gui.GetClassName(root) in shell_classes:
                        return True
        menus=[]
        def collect(h,_):
            if win32gui.IsWindowVisible(h) and win32gui.GetClassName(h) == '#32768':
                menus.append(h)
            return True
        win32gui.EnumWindows(collect,None)
        return bool(menus)
    except Exception:
        return False

def webcam_keep_below_dialogs(hwnd):
    # Reassert topmost only when another topmost window has overtaken us.
    # Keep only explicitly topmost dialogs above the webcam.
    try:
        import win32process
        if webcam_menu_open: return
        topmost = bool(win32gui.GetWindowLong(hwnd, win32con.GWL_EXSTYLE) & win32con.WS_EX_TOPMOST)
        if webcam_shell_active():
            if topmost: win32gui.SetWindowPos(hwnd, win32con.HWND_NOTOPMOST,0,0,0,0,0x13)
            return
        foreground = win32gui.GetForegroundWindow()
        if (foreground and foreground != hwnd
                and win32process.GetWindowThreadProcessId(foreground)[1] == os.getpid()
                and win32gui.GetWindowText(foreground)
                and not win32gui.GetWindowLong(foreground, win32con.GWL_EXSTYLE) & win32con.WS_EX_TOPMOST):
            if topmost: win32gui.SetWindowPos(hwnd, win32con.HWND_NOTOPMOST,0,0,0,0,0x13)
            return
        # Enumerate in actual Z-order; never repeatedly raise dialogs or
        # temporarily put the overlay above them.
        dialogs = []
        def collect(h, _):
            if h != webcam_hwnd and h not in webcam_fade_windows and win32gui.IsWindowVisible(h) and not win32gui.IsIconic(h):
                if (win32process.GetWindowThreadProcessId(h)[1] == os.getpid()
                        and win32gui.GetWindowText(h)
                        and win32gui.GetWindowLong(h, win32con.GWL_EXSTYLE) & win32con.WS_EX_TOPMOST):
                    dialogs.append(h)
            return True
        win32gui.EnumWindows(collect, None)
        # Click previews are topmost too; keep them above both the webcam
        # and its outgoing fade surfaces without activating any window.
        previews = {h for h, _ in preview_windows if win32gui.IsWindow(h)}
        if previews:
            # Raise only previews that have a non-preview window above them.
            for h, _ in preview_windows:
                if h not in previews: continue
                above = win32gui.GetWindow(h, win32con.GW_HWNDPREV)
                while above and above in previews:
                    above = win32gui.GetWindow(above, win32con.GW_HWNDPREV)
                if above:
                    win32gui.SetWindowPos(h, win32con.HWND_TOPMOST,0,0,0,0,0x13)
        protected = set(dialogs) | previews
        if protected:
            ordered = []
            def collect_protected(h, _):
                if h in protected: ordered.append(h)
                return True
            win32gui.EnumWindows(collect_protected, None)
            if ordered:
                anchor = ordered[-1]
                if not topmost or win32gui.GetWindow(anchor, win32con.GW_HWNDNEXT) != hwnd:
                    win32gui.SetWindowPos(hwnd, anchor,0,0,0,0,0x13)
                return
        h = win32gui.GetWindow(hwnd, win32con.GW_HWNDPREV)
        while h and h in webcam_fade_windows:
            h = win32gui.GetWindow(h, win32con.GW_HWNDPREV)
        if not topmost or h:
            win32gui.SetWindowPos(hwnd, win32con.HWND_TOPMOST,0,0,0,0,0x13)
    except Exception:
        pass

# React to shell Z-order changes even between camera frames.
webcam_event_hooks = []
webcam_event_callback = None
webcam_event_busy = False

def webcam_install_zorder_hooks():
    global webcam_event_callback
    if webcam_event_hooks: return
    user = ctypes.windll.user32
    callback_type = ctypes.WINFUNCTYPE(None, wintypes.HANDLE, wintypes.DWORD,
        wintypes.HWND, ctypes.c_long, ctypes.c_long, wintypes.DWORD, wintypes.DWORD)
    @callback_type
    def changed(hook, event, hwnd, obj, child, thread, timestamp):
        global webcam_event_busy
        if webcam_event_busy or not webcam_hwnd or not hwnd or obj != 0 or child != 0:
            return
        try:
            if not win32gui.IsWindowVisible(webcam_hwnd): return
            if event != 3 and win32gui.GetClassName(hwnd) not in ('Shell_TrayWnd', 'Shell_SecondaryTrayWnd', '#32769', '#32768', 'NotifyIconOverflowWindow'):
                return
            webcam_event_busy = True
            webcam_keep_below_dialogs(webcam_hwnd)
            webcam_order_fade()
        except Exception:
            pass
        finally:
            webcam_event_busy = False
    webcam_event_callback = changed
    user.SetWinEventHook.argtypes = [wintypes.DWORD, wintypes.DWORD, wintypes.HMODULE,
        callback_type, wintypes.DWORD, wintypes.DWORD, wintypes.DWORD]
    user.SetWinEventHook.restype = wintypes.HANDLE
    for event in (3, 0x8004, 0x8002, 0x8003):  # foreground, reorder, show, hide
        hook = user.SetWinEventHook(event,event,None,changed,0,0,2)
        if hook: webcam_event_hooks.append(hook)

def webcam_remove_zorder_hooks():
    user = ctypes.windll.user32
    user.UnhookWinEvent.argtypes = [wintypes.HANDLE]
    for hook in webcam_event_hooks: user.UnhookWinEvent(hook)
    webcam_event_hooks.clear()


def webcam_order_fade():
    if not webcam_hwnd: return
    try:
        anchor = webcam_hwnd
        main_top = bool(win32gui.GetWindowLong(anchor, win32con.GWL_EXSTYLE) & win32con.WS_EX_TOPMOST)
        for hwnd in webcam_fade_windows:
            if not win32gui.IsWindowVisible(hwnd): continue
            top = bool(win32gui.GetWindowLong(hwnd, win32con.GWL_EXSTYLE) & win32con.WS_EX_TOPMOST)
            if top != main_top or win32gui.GetWindow(anchor, win32con.GW_HWNDNEXT) != hwnd:
                win32gui.SetWindowPos(hwnd, anchor,0,0,0,0,0x13)
            anchor = hwnd
    except Exception:
        pass

# Reuse premultiplied pixel data for the static outgoing surface.
webcam_pixel_cache = {}

def webcam_draw(im, x, y, opacity, opaque_frame=False, hwnd=None):
    global webcam_last_surface, webcam_last_surface_alpha
    main_surface = hwnd is None
    if hwnd is None:
        hwnd = webcam_window()
        webcam_last_surface = (im,x,y,opaque_frame)
    cached = webcam_pixel_cache.get(hwnd)
    if cached is not None and cached[0] is im and cached[1] == opaque_frame:
        w,h,data = cached[2:]
    else:
        if opaque_frame:
            h,w = im.shape[:2]
            data = cv2.cvtColor(im, cv2.COLOR_BGR2BGRA).tobytes()
        else:
            w,h = im.size
            a = np.asarray(im, dtype=np.uint8)
            bgra = cv2.cvtColor(a, cv2.COLOR_RGBA2BGRA)
            alpha = bgra[:,:,3]
            for c in range(3):
                bgra[:,:,c] = cv2.multiply(bgra[:,:,c], alpha, scale=1/255)
            data = bgra.tobytes()
        webcam_pixel_cache[hwnd] = (im,opaque_frame,w,h,data)
    dc = win32gui.GetDC(0)
    mem = win32gui.CreateCompatibleDC(dc)
    bmi = ctypes.create_string_buffer(40)
    import struct
    struct.pack_into('<IiiHHIIiiII', bmi,0,40,w,-h,1,32,0,0,0,0,0,0)
    bits = ctypes.c_void_p()
    gdi = ctypes.windll.gdi32
    gdi.CreateDIBSection.argtypes = [ctypes.c_void_p,ctypes.c_void_p,ctypes.c_uint,ctypes.POINTER(ctypes.c_void_p),ctypes.c_void_p,ctypes.c_uint]
    gdi.CreateDIBSection.restype = ctypes.c_void_p
    bmp = gdi.CreateDIBSection(dc,bmi,0,ctypes.byref(bits),None,0)
    if not bmp:
        win32gui.DeleteDC(mem); win32gui.ReleaseDC(0,dc); return
    old = win32gui.SelectObject(mem,bmp)
    try:
        ctypes.memmove(bits,data,len(data))
        win32gui.UpdateLayeredWindow(hwnd,dc,(x,y),(w,h),mem,(0,0),0,(0,0,round(opacity*255),1),2)
        if main_surface:
            webcam_last_surface_alpha = round(opacity*255)/255
        if not win32gui.IsWindowVisible(hwnd):
            win32gui.ShowWindow(hwnd,win32con.SW_SHOWNOACTIVATE)
            if hwnd == webcam_hwnd: webcam_keep_below_dialogs(hwnd)
            else: webcam_order_fade()
    finally:
        win32gui.SelectObject(mem,old); win32gui.DeleteObject(bmp); win32gui.DeleteDC(mem); win32gui.ReleaseDC(0,dc)

def webcam_dialog_moving():
    class GUIINFO(ctypes.Structure):
        _fields_=[('cbSize',wintypes.DWORD),('flags',wintypes.DWORD)]+[(k,wintypes.HWND) for k in ('active','focus','capture','menu','move','caret')]+[('rect',wintypes.RECT)]
    info=GUIINFO(); info.cbSize=ctypes.sizeof(info)
    if ctypes.windll.user32.GetGUIThreadInfo(0,ctypes.byref(info)) and info.flags & 2:
        return True
    return webcam_dialog is not None and time.monotonic()-getattr(webcam_dialog,'last_move',0)<.25

def webcam_fade_window():
    used = {entry[0] for entry in webcam_outgoing.values()}
    for hwnd in webcam_fade_windows:
        if hwnd not in used: return hwnd
    webcam_window()
    hwnd = win32gui.CreateWindowEx(0x08080088, 'BrilliantScreenRecorderWebcamOverlay', '', win32con.WS_POPUP,0,0,1,1,0,0,win32api.GetModuleHandle(None),None)
    webcam_fade_windows.append(hwnd)
    return hwnd

def overlay_monitors():
    infos = [win32api.GetMonitorInfo(h) for h, _, _ in win32api.EnumDisplayMonitors()]
    return sorted(infos, key=lambda i: (not bool(i['Flags'] & 1), i['Device']))


def overlay_monitor_info():
    infos = overlay_monitors()
    return next((i for i in infos if i['Device'] == webcam_cfg['monitor']), infos[0])


def select_overlay_monitor(device):
    webcam_cfg['monitor'] = device
    webcam_save()


def webcam_zoomed_frame(frame):
    global webcam_zoom_cache
    if frame is None: return None
    optical = webcam_optical_factor if frame is not webcam_placeholder else 1.0
    factor = max(1.0, webcam_cfg['zoom']/100/optical)
    if factor <= 1.001: return frame
    key = (factor, webcam_cfg['pan_x'], webcam_cfg['pan_y'])
    if webcam_zoom_cache[0] is frame and webcam_zoom_cache[1] == key:
        return webcam_zoom_cache[2]
    h,w = frame.shape[:2]
    cw,ch = max(1,round(w/factor)),max(1,round(h/factor))
    x = max(0,min(w-cw,round(webcam_cfg['pan_x']*w-cw/2)))
    y = max(0,min(h-ch,round(webcam_cfg['pan_y']*h-ch/2)))
    result = cv2.resize(frame[y:y+ch,x:x+cw],(w,h),interpolation=cv2.INTER_LINEAR)
    webcam_zoom_cache = (frame,key,result)
    return result


def webcam_anchor_dest(crop,l,t,w,h,scale):
    iw,ih=max(1,(crop[2]-crop[0])*scale),max(1,(crop[3]-crop[1])*scale)
    n=webcam_cfg['position']-1; col=n%3; row=2-n//3
    hx=max(0,(w-iw)/2); hy=max(0,(h-ih)/2)
    x=[l+hx*webcam_cfg['left']/100,l+hx,l+w-iw-hx*webcam_cfg['right']/100][col]
    y=[t+hy*webcam_cfg['top']/100,t+hy,t+h-ih-hy*webcam_cfg['bottom']/100][row]
    return (x,y,iw,ih)

def webcam_tick():
    global webcam_full, webcam_reset_full_on_hide, webcam_hwnd
    global webcam_wanted, webcam_alpha, webcam_last, webcam_rect, webcam_render_key, webcam_render_frame, webcam_transition, webcam_display_mode, webcam_mapping, webcam_display_position
    now = time.monotonic(); dt = now-webcam_last; webcam_last=now
    target = bool(webcam_cfg['enabled'])
    if target: webcam_reset_full_on_hide=False
    speed = webcam_cfg['fade']/1000
    step = min(1,dt/speed) if speed else 1
    # A stalled UI tick must not consume the entire visible fade.
    if speed:
        step = min(step, 0.05/speed)
    webcam_wanted = target or webcam_alpha>0 or bool(webcam_outgoing) or webcam_dialog is not None
    if webcam_hwnd and win32gui.IsWindowVisible(webcam_hwnd): webcam_keep_below_dialogs(webcam_hwnd)
    webcam_order_fade()
    if webcam_dialog_moving():
        return
    frame = webcam_frame if webcam_cfg['device'] > 0 and webcam_frame is not None else webcam_placeholder
    source_frame = frame
    # Prioritize the settings canvas while the mouse is captured there.
    canvas = webcam_vars.get('canvas') if webcam_dialog is not None else None
    dragging = canvas is not None and getattr(canvas, 'preview_dragging', False)
    if dragging:
        webcam_preview(source_frame, force=True, use_source=True)
        # Mask movement invalidates the full-resolution desktop composite.
        # Defer that work until release so it cannot stall the canvas.
        if webcam_drag and (webcam_drag[0] == 'mask' or webcam_drag_pair is not None):
            return
        if now - getattr(canvas, 'last_desktop_drag_update', 0) < .10:
            return
        canvas.last_desktop_drag_update = now
    frame = webcam_zoomed_frame(source_frame)
    shared_composite = None
    if webcam_dialog is not None and not dragging:
        shared_composite = webcam_preview(source_frame, force=True, zoomed_frame=frame, use_source=True)
    if frame is None or (not target and webcam_alpha<=0 and not webcam_outgoing):
        for hwnd in webcam_fade_windows: win32gui.ShowWindow(hwnd,win32con.SW_HIDE)
        webcam_outgoing.clear()
        webcam_alpha=0.0
        if not target and webcam_reset_full_on_hide:
            webcam_full=False; webcam_reset_full_on_hide=False
        if webcam_hwnd: win32gui.ShowWindow(webcam_hwnd,win32con.SW_HIDE)
        webcam_rect=None
        webcam_transition=None
        webcam_render_key=None
        webcam_render_frame=None
    else:
        fh,fw = frame.shape[:2]
        area = get_virtual_screen()
        l,t,w,h = (area[k] for k in ('left','top','width','height'))
        crop = (0,0,fw,fh) if webcam_full else webcam_crop((fw,fh))
        if webcam_full:
            l,t,w,h = overlay_monitor_info()['Monitor']
            w-=l; h-=t
            # Fullscreen owns the entire monitor, including letterbox bars.
            dest=(l,t,w,h)
        else:
            l,t,r,b = overlay_monitor_info()['Work']
            w,h=r-l,b-t
            scale=webcam_cfg['size']/100
            dest=webcam_anchor_dest(crop,l,t,w,h,scale)
        # Each visible location owns its own opacity. Never multiply two fades.
        changed = webcam_rect is not None and (webcam_display_mode != webcam_full or (webcam_rect != dest and webcam_display_position != (webcam_cfg['position'], overlay_monitor_info()['Device'])))
        if changed and target:
            old_key = (webcam_display_mode, webcam_display_position, webcam_rect)
            new_key = (webcam_full, (webcam_cfg['position'], overlay_monitor_info()['Device']), dest)
            if speed and webcam_last_surface is not None and webcam_hwnd:
                # Keep the actual layered window at its existing location.
                # Copying it to another visible window briefly composites both
                # surfaces, causing an opacity flash during interrupted fades.
                old_hwnd = webcam_hwnd
                previous = webcam_outgoing.pop(new_key, None)
                if previous:
                    next_hwnd = previous[0]
                else:
                    next_hwnd = webcam_fade_window()
                webcam_fade_windows.remove(next_hwnd)
                webcam_fade_windows.append(old_hwnd)
                webcam_outgoing[old_key] = (old_hwnd, webcam_last_surface, webcam_last_surface_alpha)
                webcam_hwnd = next_hwnd
                webcam_alpha = previous[2] if previous else 0.0
                webcam_render_key = None
                webcam_render_frame = None
            else:
                webcam_alpha = 0.0
            if not speed: webcam_alpha = 1.0
        else:
            webcam_alpha = min(1,webcam_alpha+step) if target else max(0,webcam_alpha-step)
        webcam_rect=dest
        webcam_display_mode=webcam_full
        webcam_display_position=(webcam_cfg['position'], overlay_monitor_info()['Device'])
        for location, (hwnd, surface, alpha) in list(webcam_outgoing.items()):
            # A newly retired surface starts at exactly its last drawn opacity.
            if changed and target and location == old_key and alpha > 0:
                continue  # This window already displays exactly this opacity.
            alpha = max(0,alpha-step)
            if alpha <= 0:
                win32gui.ShowWindow(hwnd,win32con.SW_HIDE)
                webcam_pixel_cache.pop(hwnd,None)
                del webcam_outgoing[location]
            else:
                old_im,old_x,old_y,old_opaque=surface
                webcam_draw(old_im,old_x,old_y,alpha,old_opaque,hwnd=hwnd)
                webcam_outgoing[location]=(hwnd,surface,alpha)
        crop=(0,0,fw,fh) if webcam_display_mode else webcam_crop((fw,fh))
        opacity=webcam_alpha
        x,y,iw,ih=map(round,webcam_rect)
        size = (max(1,iw),max(1,ih))
        key = (x,y,size,round(opacity*255),webcam_display_mode,webcam_cfg['mask_show'],webcam_cfg['decoration_show'],webcam_cfg['mask'],webcam_cfg['mask_scale'],webcam_cfg['mx'],webcam_cfg['my'],webcam_cfg['decoration'],webcam_cfg['decoration_scale'],webcam_cfg['dx'],webcam_cfg['dy'],webcam_cfg['snapped'],webcam_cfg['zoom'],webcam_cfg['pan_x'],webcam_cfg['pan_y'],image_revision(webcam_cfg['mask']),image_revision(webcam_cfg['decoration']))
        if webcam_hwnd and win32gui.IsWindowVisible(webcam_hwnd):
            webcam_keep_below_dialogs(webcam_hwnd)
        if frame is webcam_render_frame and key == webcam_render_key:
            return
        if frame is webcam_render_frame and webcam_render_key is not None and key[:3] == webcam_render_key[:3] and key[4:] == webcam_render_key[4:] and webcam_last_surface is not None:
            im,old_x,old_y,opaque = webcam_last_surface
            webcam_draw(im,old_x,old_y,opacity,opaque)
        elif webcam_display_mode or not (webcam_layer_visible('mask') or webcam_layer_visible('decoration')):
            # Always resize directly from the original camera frame.
            if webcam_display_mode:
                scale = min(size[0]/fw, size[1]/fh)
                rw, rh = max(1, round(fw*scale)), max(1, round(fh*scale))
                ox, oy = (size[0]-rw)//2, (size[1]-rh)//2
                fitted = cv2.resize(frame, (rw,rh), interpolation=cv2.INTER_AREA if scale<1 else cv2.INTER_LINEAR)
                resized = np.zeros((size[1],size[0],3), dtype=np.uint8)
                resized[oy:oy+rh, ox:ox+rw] = fitted
                webcam_mapping=(x+ox,y+oy,rw/fw,rh/fh,fw,fh)
            else:
                resized = cv2.resize(frame, size, interpolation=cv2.INTER_AREA if iw<fw else cv2.INTER_LINEAR)
                webcam_mapping=(x,y,iw/fw,ih/fh,fw,fh)
            webcam_draw(resized,x,y,opacity,opaque_frame=True)
        else:
            held_crop = webcam_decoration_anchor((fw,fh))
            im = shared_composite if shared_composite is not None and held_crop is None else webcam_image(frame, include_decoration=held_crop is None)
            # The mask determines the anchor; the decoration never changes geometry.
            # Keep the full camera raster at a constant scale while the mask
            # changes size. Deriving scale from rounded crop dimensions makes
            # the camera raster fluctuate by several pixels during resizing.
            scale=webcam_cfg['size']/100
            output_size=(max(1,round(fw*scale)),max(1,round(fh*scale)))
            sx,sy=output_size[0]/fw,output_size[1]/fh
            # Round only the final raster origin, not the anchor and crop separately.
            n=webcam_cfg['position']-1; col=n%3; row=2-n//3
            scaled_crop=(crop[0]*sx,crop[1]*sy,crop[2]*sx,crop[3]*sy)
            ax,ay,_,_=webcam_anchor_dest(scaled_crop,l,t,w,h,1)
            cx=webcam_cfg['mx']*output_size[0] if webcam_layer_visible('mask') else output_size[0]/2
            cy=webcam_cfg['my']*output_size[1] if webcam_layer_visible('mask') else output_size[1]/2
            ox=round(l+w/2-cx) if col==1 else round(ax-scaled_crop[0])
            oy=round(t+h/2-cy) if row==1 else round(ay-scaled_crop[1])
            webcam_mapping=(ox,oy,sx,sy,fw,fh)
            if webcam_layer_visible('decoration') or webcam_layer_visible('mask'):
                surface=im.resize(output_size,Image.Resampling.BILINEAR)
                if held_crop is not None:
                    d=webcam_decoration((fw,fh))
                    if d:
                        art,ax,ay=d
                        hx,hy,hw,hh=webcam_anchor_dest(held_crop,l,t,w,h,webcam_cfg['size']/100)
                        dw,dh=output_size
                        dsx,dsy=sx,sy
                        layer=Image.new('RGBA',(fw,fh)); layer.alpha_composite(art,(ax,ay))
                        layer=layer.resize((dw,dh),Image.Resampling.BILINEAR)
                        dx=round(hx-held_crop[0]*dsx); dy=round(hy-held_crop[1]*dsy)
                        left,top=min(ox,dx),min(oy,dy)
                        right,bottom=max(ox+surface.width,dx+dw),max(oy+surface.height,dy+dh)
                        combined=Image.new('RGBA',(right-left,bottom-top))
                        combined.alpha_composite(surface,(ox-left,oy-top))
                        combined.alpha_composite(layer,(dx-left,dy-top))
                        surface,ox,oy=combined,left,top
                webcam_draw(surface,ox,oy,opacity)
            else:
                webcam_draw(im.crop(crop).resize(size,Image.Resampling.BILINEAR),x,y,opacity)
        webcam_order_fade()
        webcam_render_frame, webcam_render_key = frame, key

def webcam_preview_hover(canvas):
    canvas.delete('layer_hover')
    frame=getattr(canvas,'last_source_frame',None)
    size=getattr(canvas,'preview_size',None)
    point=getattr(canvas,'hover_point',None)
    if frame is None or not size or point is None: return
    fw,fh=frame.shape[1],frame.shape[0]
    pw,ph=size
    ox=(canvas.winfo_width()-pw)//2; oy=(canvas.winfo_height()-ph)//2
    sx,sy=pw/fw,ph/fh
    kind=webcam_hit_layer((point[0]-ox)/sx,(point[1]-oy)/sy,(fw,fh))
    if kind is None: return
    if kind=='decoration':
        art,x,y=webcam_decoration((fw,fh))
        box=(x,y,x+art.width,y+art.height)
    elif kind=='mask': box=webcam_mask_box((fw,fh))
    else: box=(0,0,fw,fh)
    l,t,r,b=box
    l,t,r,b=round(ox+l*sx),round(oy+t*sy),round(ox+r*sx),round(oy+b*sy)
    # Filled one-pixel strips keep the entire outline inside the image.
    for coords in ((l,t,r,t+1),(l,b-1,r,b),(l,t,l+1,b),(r-1,t,r,b)):
        canvas.create_rectangle(*coords,fill=webcam_cfg['hover_color'],outline='',tags='layer_hover')
    canvas.tag_raise('zoom_label')


def webcam_drag_preview_image(frame, canvas, cw, ch):
    # Composite at the canvas resolution only. Keep source-space geometry
    # and the original mask/decoration caches intact for desktop/recording.
    fh, fw = frame.shape[:2]
    scale = min(cw/fw, ch/fh)
    pw, ph = max(1, round(fw*scale)), max(1, round(fh*scale))
    pw, ph = (cw if cw-pw<=2 else pw), (ch if ch-ph<=2 else ph)
    optical = webcam_optical_factor if frame is not webcam_placeholder else 1.0
    factor = max(1.0, webcam_cfg['zoom']/100/optical)
    sw, sh = max(1, round(fw/factor)), max(1, round(fh/factor))
    x = max(0, min(fw-sw, round(webcam_cfg['pan_x']*fw-sw/2)))
    y = max(0, min(fh-sh, round(webcam_cfg['pan_y']*fh-sh/2)))
    source_key = (pw, ph, x, y, sw, sh)
    cached = getattr(canvas, 'drag_camera_cache', None)
    if cached is None or cached[0] is not frame or cached[1] != source_key:
        pixels = cv2.resize(frame[y:y+sh,x:x+sw], (pw,ph), interpolation=cv2.INTER_LINEAR)
        cached = (frame, source_key, Image.fromarray(cv2.cvtColor(pixels, cv2.COLOR_BGR2RGB)).convert('RGBA'))
        canvas.drag_camera_cache = cached
    im = cached[2].copy()
    sx, sy = pw/fw, ph/fh
    def scaled_layer(layer, name):
        size = (max(1, round(layer.width*sx)), max(1, round(layer.height*sy)))
        cache = getattr(canvas, 'drag_layer_cache', {})
        old = cache.get(name)
        if old is None or old[0] is not layer or old[1] != size:
            old = (layer, size, layer.resize(size, Image.Resampling.BILINEAR))
            cache[name] = old
            canvas.drag_layer_cache = cache
        return old[2]
    mask = webcam_mask((fw,fh))
    if mask is not None:
        mx,my,_,_ = webcam_mask_box((fw,fh))
        pos = (round(mx*sx), round(my*sy))
        video = scaled_layer(mask[0], 'mask')
        shadow = scaled_layer(mask[1], 'shadow')
        # Composite only the mask rectangle, not the entire preview raster.
        left, top = pos
        right, bottom = min(pw, left + video.width), min(ph, top + video.height)
        region = (left, top, right, bottom)
        extent = (0, 0, right-left, bottom-top)
        patch = im.crop(region)
        patch.putalpha(video.crop(extent))
        base = Image.new('RGBA', patch.size)
        base.putalpha(shadow.crop(extent))
        im = Image.new('RGBA', (pw,ph))
        im.paste(Image.alpha_composite(base, patch), pos)
    d = webcam_decoration((fw,fh))
    if d:
        art,dx,dy = d
        im.alpha_composite(scaled_layer(art, 'decoration'), (round(dx*sx),round(dy*sy)))
    return im


def webcam_preview(frame, force=False, zoomed_frame=None, use_source=False):
    # Always start from the current unzoomed camera source, not the previous preview.
    if not use_source:
        frame = webcam_frame if webcam_cfg['device'] > 0 and webcam_frame is not None else webcam_placeholder
    canvas=webcam_vars['canvas']
    now=time.monotonic()
    if not force and now-getattr(canvas,'last_preview',0)<.10: return
    canvas.last_source_frame=frame
    canvas.last_preview=now
    cx,cy=canvas.winfo_width()/2,canvas.winfo_height()/2
    if frame is None:
        if getattr(canvas,'last_status',None)==webcam_status: return
        canvas.last_status=webcam_status
        canvas.last_key=None
        canvas.delete('all')
        canvas.create_text(cx,cy,text=webcam_status,fill='white'); return
    fade_start=getattr(canvas,'fade_start',None)
    duration=webcam_cfg['fade']/1000
    opacity=min(1,max(0,(now-fade_start)/duration)) if fade_start is not None and duration else 1
    if opacity>=1: canvas.fade_start=None
    # Cache the full-opacity preview separately from the animation. Only
    # image-affecting settings invalidate the expensive composite and resize.
    cw,ch=max(1,canvas.winfo_width()),max(1,canvas.winfo_height())
    image_keys=('mask_show','mask','mask_scale','mx','my','decoration_show',
                'decoration','decoration_scale','dx','dy','snapped','zoom','pan_x','pan_y')
    dragging = getattr(canvas, "preview_dragging", False)
    key=(id(frame),webcam_optical_factor,cw,ch,dragging,tuple(webcam_cfg[k] for k in image_keys),
         image_revision(webcam_cfg['mask']),image_revision(webcam_cfg['decoration']))
    alpha=round(opacity*255)
    if getattr(canvas,'last_key',None)==(key,alpha):
        return canvas.preview_composite
    if getattr(canvas,'preview_image_key',None)!=key or getattr(canvas,'preview_source',None) is not frame:
        if dragging:
            composite = None
            im = webcam_drag_preview_image(frame, canvas, cw, ch)
        else:
            composite=webcam_image(zoomed_frame if use_source else webcam_zoomed_frame(frame))
            scale=min(cw/composite.width,ch/composite.height)
            im=composite.resize((max(1,round(composite.width*scale)),max(1,round(composite.height*scale))),Image.Resampling.BILINEAR)
            pw,ph=im.size
            target=(cw if cw-pw<=2 else pw,ch if ch-ph<=2 else ph)
            if target!=im.size:
                im=im.resize(target,Image.Resampling.LANCZOS)
        canvas.preview_image_key=key
        canvas.preview_source=frame
        canvas.preview_composite=composite
        canvas.preview_base=im
        canvas.preview_alpha=im.getchannel('A')
    composite=canvas.preview_composite
    im=canvas.preview_base
    ox,oy=(cw-im.width)//2,(ch-im.height)//2
    if alpha<255:
        im=im.copy()
        im.putalpha(canvas.preview_alpha.point([(a*alpha+127)//255 for a in range(256)]))
    canvas.last_key=(key,alpha); canvas.last_status=None
    photo = getattr(canvas, 'photo', None)
    if dragging and photo is not None and (photo.width(), photo.height()) == im.size:
        photo.paste(im)
    else:
        photo = ImageTk.PhotoImage(im)
    preview_size=im.size
    canvas.photo=photo
    if getattr(canvas,'image_item',None) and canvas.type(canvas.image_item):
        canvas.itemconfigure(canvas.image_item,image=photo)
        canvas.coords(canvas.image_item,ox,oy)
    else:
        canvas.delete('all')
        canvas.image_item=canvas.create_image(ox,oy,image=photo,anchor="nw")
    canvas.tag_raise('zoom_label')
    canvas.preview_size=preview_size
    webcam_preview_hover(canvas)
    # Let Tk paint normally; forcing idle work here blocks mouse input.
    return composite

def open_webcam_settings():
    global webcam_dialog, webcam_vars
    if webcam_dialog is not None: raise_dialog(webcam_dialog); return
    win=webcam_dialog=tk.Toplevel(ui_root)
    win.withdraw()
    win.title('Webcam overlay settings')
    win.resizable(False,False)
    def moved(e):
        if e.widget is win:
            position=(e.x,e.y)
            if position!=getattr(win,'last_position',None):
                win.last_position=position; win.last_move=time.monotonic()
    win.bind('<Configure>',moved)
    x,y=win32gui.GetCursorPos()
    def px(n): return scaled_indicator_diameter(n,x,y)
    font=('Segoe UI',-px(13))
    style=ttk.Style(win)
    for kind in ('TLabel','TButton','TEntry','TSpinbox','TRadiobutton','TCheckbutton','TLabelframe.Label'):
        style.configure('Webcam.'+kind,font=font)
    webcam_vars={}
    # Keep the dialog within the monitor work area at high DPI.
    l,t,r,b=win32api.GetMonitorInfo(win32api.MonitorFromPoint((x,y),2))['Work']
    preview_w=min(px(480),max(px(160),int((b-t)*.35*16/9)))
    preview_h=round(preview_w*9/16)
    viewport=tk.Canvas(win, highlightthickness=0, borderwidth=0, bg=win.cget("bg"))
    content=ttk.Frame(viewport)
    content_id=viewport.create_window(0,0,anchor="nw",window=content)
    scrollbar=ttk.Scrollbar(win,orient="vertical",command=viewport.yview)
    viewport.configure(yscrollcommand=scrollbar.set)
    canvas=tk.Canvas(content,width=preview_w,height=preview_h,bg='black',highlightthickness=0)
    canvas.grid(row=0,column=0,columnspan=3,sticky='ew',padx=px(14),pady=(px(12),px(8)))
    webcam_vars['canvas']=canvas
    def clamp_mask_position():
        frame = getattr(canvas, 'last_source_frame', None)
        if frame is None:
            frame = webcam_frame if webcam_cfg['device'] > 0 and webcam_frame is not None else webcam_placeholder
        if frame is None: return
        h, w = frame.shape[:2]
        mask = webcam_mask((w,h))
        if mask is None: return
        mw, mh = mask[0].size
        for key, half in (('mx', mw/(2*w)), ('my', mh/(2*h))):
            webcam_cfg[key] = max(half, min(1-half, webcam_cfg[key]))
    control_pad=px(14)  # Shared left inset, matching the Video device dropdown.
    size_keys=('mask_scale','decoration_scale')
    syncing_sizes=False
    size_labels={}
    def resize_layers(key, value):
        nonlocal syncing_sizes
        global webcam_resize_anchor
        keys=size_keys if webcam_cfg['tie'] and webcam_cfg['mask'] and webcam_cfg['decoration'] else (key,)
        delta=max(max(1-webcam_cfg[k] for k in keys),min(min(100-webcam_cfg[k] for k in keys),value-webcam_cfg[key]))
        values={k:webcam_cfg[k]+delta for k in keys}
        anchor = None
        frame = getattr(canvas, 'last_source_frame', None)
        if frame is None:
            frame = webcam_frame if webcam_cfg['device'] > 0 and webcam_frame is not None else webcam_placeholder
        if (key == 'mask_scale' and not webcam_cfg['tie'] and not webcam_cfg['snapped']
                and webcam_layer_visible('mask') and webcam_layer_visible('decoration') and frame is not None):
            dims = (frame.shape[1], frame.shape[0])
            anchor = webcam_decoration_anchor(dims) or webcam_crop(dims)
        syncing_sizes=True
        try:
            webcam_cfg.update(values)
            for k,v in values.items():
                webcam_vars[k].set(v)
                size_labels[k].configure(text=str(v)+'%')
                for hwnd,var,step,lo in controls:
                    if var is webcam_vars[k]: win32gui.SendMessage(hwnd,0x405,1,round((v-lo)/step))
        finally:
            syncing_sizes=False
        if 'mask_scale' in values: clamp_mask_position()
        if anchor is not None:
            webcam_resize_anchor = (webcam_anchor_signature(dims), anchor)
        request_preview(); request_save()
    controls=[]
    wheel_callbacks=[]
    preview_wheels=queue.SimpleQueue()
    preview_rect=[(0,0,0,0)]
    refresh_job=None
    save_job=None
    def flush_save():
        nonlocal save_job
        save_job=None
        webcam_save()
    def request_save():
        nonlocal save_job
        if save_job is not None: win.after_cancel(save_job)
        save_job=win.after(150,flush_save)
    def refresh_preview():
        nonlocal refresh_job
        refresh_job=None
        if webcam_dialog is win:
            webcam_preview(None, force=True)
    def request_preview():
        nonlocal refresh_job
        if refresh_job is None: refresh_job=win.after(8,refresh_preview)
    class Common(ctypes.Structure):
        _fields_=[('dwSize',wintypes.DWORD),('dwICC',wintypes.DWORD)]
    common=Common(ctypes.sizeof(Common),4)
    ctypes.windll.comctl32.InitCommonControlsEx(ctypes.byref(common))
    def field(row,label,key,lo,hi):
        ttk.Label(content,style='Webcam.TLabel',text=label).grid(row=row,column=0,sticky='w',padx=px(14))
        var=tk.IntVar(value=max(lo,min(hi,webcam_cfg[key]))); webcam_vars[key]=var
        step=50 if key=='fade' else 1
        if key=='device':
            ttk.Spinbox(content,style='Webcam.TSpinbox',from_=lo,to=hi,textvariable=var).grid(row=row,column=1,columnspan=2,sticky='ew',padx=control_pad)
        else:
            group=ttk.Frame(content); group.grid(row=row,column=1,columnspan=2,sticky='ew',padx=control_pad)
            holder=tk.Frame(group,width=px(180),height=px(30)); holder.pack(side='left',fill='x',expand=True); holder.pack_propagate(False); holder.update_idletasks()
            hwnd=win32gui.CreateWindowEx(0,'msctls_trackbar32','',0x50010001,0,0,px(180),px(30),holder.winfo_id(),0,0,None)
            holder.bind('<Configure>',lambda e:win32gui.MoveWindow(hwnd,0,0,e.width,e.height,True) if win32gui.IsWindow(hwnd) and win32gui.GetClientRect(hwnd)[2:]!=(e.width,e.height) else None)
            send=win32gui.SendMessage
            send(hwnd,0x407,0,0); send(hwnd,0x408,1,(hi-lo)//step); send(hwnd,0x414,max(1,(hi-lo)//step//10),0); send(hwnd,0x417,0,1); send(hwnd,0x405,1,round((var.get()-lo)/step))
            value_label=ttk.Label(group,style='Webcam.TLabel',width=8,anchor='e'); value_label.pack(side='right')
            controls.append((hwnd,var,step,lo))
            if key in size_keys: size_labels[key]=value_label
            if True:
                comctl=ctypes.windll.comctl32
                proc_type=ctypes.WINFUNCTYPE(ctypes.c_ssize_t,wintypes.HWND,wintypes.UINT,ctypes.c_size_t,ctypes.c_ssize_t,ctypes.c_size_t,ctypes.c_size_t)
                comctl.DefSubclassProc.argtypes=[wintypes.HWND,wintypes.UINT,ctypes.c_size_t,ctypes.c_ssize_t]
                comctl.DefSubclassProc.restype=ctypes.c_ssize_t
                comctl.SetWindowSubclass.argtypes=[wintypes.HWND,proc_type,ctypes.c_size_t,ctypes.c_size_t]
                comctl.RemoveWindowSubclass.argtypes=[wintypes.HWND,proc_type,ctypes.c_size_t]
                dragging = False
                drag_offset = 0
                def drag_position(h, x):
                    channel, thumb = wintypes.RECT(), wintypes.RECT()
                    send(h,0x41A,0,ctypes.addressof(channel))
                    send(h,0x419,0,ctypes.addressof(thumb))
                    half = (thumb.right-thumb.left)/2
                    left, right = channel.left+half, channel.right-half
                    maximum = (hi-lo)//step
                    value = max(0,min(maximum,round((x-drag_offset-left)*maximum/max(1,right-left))))
                    if value != send(h,0x400,0,0):
                        send(h,0x405,1,value)
                @proc_type
                def wheel(h,msg,wp,lp,sid,ref):
                    nonlocal dragging, drag_offset
                    # Keep mouse tracking outside the native trackbar's modal loop.
                    # Tk's normal polling can then update both views during dragging.
                    if msg in (0x201,0x203):
                        x=ctypes.c_short(lp & 0xffff).value
                        thumb=wintypes.RECT()
                        send(h,0x419,0,ctypes.addressof(thumb))
                        drag_offset=x-(thumb.left+thumb.right)/2 if thumb.left<=x<thumb.right else 0
                        win32gui.SetFocus(h)
                        win32gui.SetCapture(h)
                        dragging=True
                        drag_position(h,x)
                        return 0
                    if msg==0x200 and dragging:
                        drag_position(h,ctypes.c_short(lp & 0xffff).value)
                        return 0
                    if msg==0x202 and dragging:
                        drag_position(h,ctypes.c_short(lp & 0xffff).value)
                        dragging=False
                        win32gui.ReleaseCapture()
                        return 0
                    if msg in (0x1f,0x215) and dragging:
                        dragging=False
                        if msg==0x1f and win32gui.GetCapture()==h: win32gui.ReleaseCapture()
                    if msg==0x20A:
                        delta=ctypes.c_short((wp>>16)&0xffff).value
                        mx,my=win32api.GetCursorPos()
                        l,t,r,b=preview_rect[0]
                        if l <= mx < r and t <= my < b:
                            preview_wheels.put((delta,mx-l,my-t))
                            return 0
                        if key not in ('left','top','right','bottom','fade'):
                            return comctl.DefSubclassProc(h,msg,wp,lp)
                        if delta:
                            value=send(h,0x400,0,0)
                            increment=2 if key=='fade' else 1
                            send(h,0x405,1,max(0,min((hi-lo)//step,value+increment*(1 if delta>0 else -1)*max(1,abs(delta)//120))))
                        return 0
                    return comctl.DefSubclassProc(h,msg,wp,lp)
                wheel_callbacks.append((hwnd,wheel))
                comctl.SetWindowSubclass(hwnd,wheel,1,0)
        def change(*_):
            try: value=var.get()
            except (ValueError,tk.TclError): return
            if key in size_keys and not syncing_sizes:
                resize_layers(key,value)
                return
            if lo<=value<=hi:
                previous=webcam_cfg[key]
                webcam_cfg[key]=value
                if key=='fade' and value!=previous:
                    canvas.fade_start=time.monotonic()
                    request_preview()
                if key=='zoom' and value==100: webcam_cfg.update(pan_x=.5,pan_y=.5)
                if key!='device':
                    if send(hwnd,0x400,0,0)!=round((value-lo)/step): send(hwnd,0x405,1,round((value-lo)/step))
                    value_label.configure(text=str(value)+(' ms' if key=='fade' else '%'))
                if syncing_sizes and key in size_keys: return
                if key in ('mask_scale', 'decoration_scale', 'zoom'):
                    request_preview()
                request_save()
        var.trace_add('write',change)
        if key!='device': value_label.configure(text=str(var.get())+(' ms' if key=='fade' else '%'))
    def poll():
        l,t=canvas.winfo_rootx(),canvas.winfo_rooty()
        preview_rect[0]=(l,t,l+canvas.winfo_width(),t+canvas.winfo_height())
        while True:
            try: delta,x,y=preview_wheels.get_nowait()
            except queue.Empty: break
            zoom_preview_delta(delta,x,y)
        if webcam_dialog_moving():
            win._webcam_poll=win.after(75,poll); return
        for hwnd,var,step,lo in controls:
            if win32gui.IsWindow(hwnd):
                value=lo+step*win32gui.SendMessage(hwnd,0x400,0,0)
                if value!=var.get(): var.set(value)
        win._webcam_poll=win.after(25,poll)
    ttk.Label(content,style='Webcam.TLabel',text='Video device').grid(row=1,column=0,sticky='w',padx=px(14))
    camera_choice=tk.StringVar(value=webcam_cfg['device_name'] or 'None')
    camera_box=ttk.Combobox(content,style='Webcam.TCombobox',font=font,textvariable=camera_choice,state='readonly',values=['None'])
    camera_box.grid(row=1,column=1,sticky='ew',padx=control_pad)
    camera_names=['None']
    def choose_camera(event=None):
        index=max(0,camera_box.current())
        webcam_cfg.update(device=index,device_name=camera_names[index] if index else '')
        resize_dialog()
        webcam_save()
    camera_box.bind('<<ComboboxSelected>>',choose_camera)
    def install_cameras(names):
        if webcam_dialog is not win: return
        camera_names[:]=['None']+names
        camera_box.configure(values=camera_names)
        saved=webcam_cfg['device_name']
        index=camera_names.index(saved) if saved in camera_names else 0
        camera_box.current(index)
        choose_camera()
    def discover_cameras():
        names=[]
        try:
            result=subprocess.run(['ffmpeg','-hide_banner','-list_devices','true','-f','dshow','-i','dummy'],capture_output=True,text=True,errors='replace',creationflags=0x08000000,timeout=8)
            import re
            video=False
            for line in result.stderr.splitlines():
                if 'DirectShow video devices' in line: video=True; continue
                if 'DirectShow audio devices' in line: video=False; continue
                if 'Alternative name' in line: continue
                match=re.search(r'"([^"\n]+)"(?:\s+\((video|audio)\))?',line)
                if match and (match.group(2)=='video' or (video and match.group(2)!='audio')): names.append(match.group(1))
        except (OSError,subprocess.SubprocessError): pass
        ui_queue.put(lambda:install_cameras(names))
    threading.Thread(target=discover_cameras,daemon=True).start()
    field(2,'Overlay size (%)','size',1,100)
    show_vars={layer:tk.BooleanVar(value=webcam_cfg[layer+'_show']) for layer in ('mask','decoration')}
    show_checks={}
    def sync_show_controls():
        for layer,var in show_vars.items():
            var.set(webcam_cfg[layer+'_show'])
            if layer in show_checks:
                show_checks[layer].configure(state='normal' if webcam_cfg[layer] else 'disabled')
    def show_changed(layer):
        value=show_vars[layer].get()
        webcam_cfg[layer+'_show']=value
        if webcam_cfg['tie']:
            other='decoration' if layer=='mask' else 'mask'
            webcam_cfg[other+'_show']=bool(value and webcam_cfg[other])
        sync_show_controls(); webcam_save(); request_preview()
    def image_changed(layer,p):
        webcam_cfg[layer+'_show']=bool(p)
        if p and webcam_cfg['tie']:
            other='decoration' if layer=='mask' else 'mask'
            webcam_cfg[other+'_show']=bool(webcam_cfg[other])
        sync_show_controls(); webcam_save(); request_preview()
    path=tk.StringVar(value=webcam_cfg['mask'])
    ttk.Label(content,style='Webcam.TLabel',text='Mask image').grid(row=3,column=0,sticky='w',padx=px(14))
    buttons_row=ttk.Frame(content); buttons_row.grid(row=3,column=1,columnspan=2,sticky='ew',padx=control_pad)
    buttons=ttk.Frame(buttons_row); buttons.pack(side='right')
    ttk.Entry(buttons_row,style='Webcam.TEntry',textvariable=path,state='readonly').pack(side='left',fill='x',expand=True,padx=(0,px(6)))
    def mask_set(p):
        webcam_cfg.update(mask=p,mx=.5,my=.5); path.set(p); image_changed('mask',p)
    def browse():
        p=filedialog.askopenfilename(parent=win,filetypes=[('Images','*.png *.bmp *.jpg *.jpeg *.webp'),('All files','*.*')])
        if p: mask_set(os.path.normpath(p))
    ttk.Button(buttons,style='Webcam.TButton',text='Browse...',command=browse).pack(side='left',padx=(0,px(6)))
    ttk.Button(buttons,style='Webcam.TButton',text='X',width=3,command=lambda:mask_set('')).pack(side='left')
    show_checks['mask']=ttk.Checkbutton(buttons,style='Webcam.TCheckbutton',text='Show',variable=show_vars['mask'],command=lambda:show_changed('mask'))
    show_checks['mask'].pack(side='left',padx=(px(6),0))
    field(4,'Mask size (%)','mask_scale',1,100)
    zoom_job = None
    pan_start = None
    def hide_zoom():
        nonlocal zoom_job
        zoom_job = None
        canvas.delete('zoom_label')
    def zoom_preview_delta(delta, mouse_x, mouse_y):
        nonlocal zoom_job
        if not delta: return
        frame=getattr(canvas,'last_source_frame',None)
        size=getattr(canvas,'preview_size',None)
        if frame is None or not size: return
        fw,fh=frame.shape[1],frame.shape[0]
        pw,ph=size
        ox=(canvas.winfo_width()-pw)//2; oy=(canvas.winfo_height()-ph)//2
        kind=webcam_hit_layer((mouse_x-ox)*fw/pw,(mouse_y-oy)*fh/ph,(fw,fh))
        if kind is None: return
        hide_preview_tooltip()
        notches=(1 if delta>0 else -1)*max(1,abs(delta)//120)
        if kind in ('mask','decoration'):
            key=kind+'_scale'
            resize_layers(key,webcam_cfg[key]+notches)
            label=f"{webcam_cfg[key]}%"
        else:
            webcam_cfg['zoom']=max(100,min(500,webcam_cfg['zoom']+10*notches))
            if webcam_cfg['zoom']==100: webcam_cfg.update(pan_x=.5,pan_y=.5)
            webcam_vars['zoom'].set(webcam_cfg['zoom'])
            label=f"{webcam_cfg['zoom']}%"
        webcam_save()
        canvas.delete('zoom_label')
        x,y=canvas.winfo_width()/2,px(24)
        item=canvas.create_text(x,y,text=label,fill='white',font=('Segoe UI',-px(18),'bold'),tags='zoom_label')
        l,t,r,b=canvas.bbox(item)
        bg=canvas.create_rectangle(l-px(8),t-px(4),r+px(8),b+px(4),fill='#222222',outline='',tags='zoom_label')
        canvas.tag_lower(bg,item)
        if zoom_job is not None: canvas.after_cancel(zoom_job)
        zoom_job=canvas.after(1100,hide_zoom)
    def zoom_preview(e):
        zoom_preview_delta(e.delta,e.x,e.y)
        return 'break'
    canvas.bind('<MouseWheel>',zoom_preview)
    def hover_move(e):
        canvas.hover_point=(e.x,e.y)
        if canvas.grab_current() != canvas: webcam_preview_hover(canvas)
    def hover_leave(e):
        canvas.hover_point=None
        canvas.delete('layer_hover')
    canvas.bind('<Motion>',hover_move,add='+')
    canvas.bind('<Enter>',hover_move,add='+')
    canvas.bind('<Leave>',hover_leave,add='+')
    def preview_press(e):
        nonlocal pan_start
        frame=getattr(canvas,'last_source_frame',None)
        if frame is None: frame=webcam_placeholder
        size=getattr(canvas,'preview_size',None)
        if frame is None or not size: return
        fw,fh=frame.shape[1],frame.shape[0]
        pw,ph=size
        ox=(canvas.winfo_width()-pw)//2; oy=(canvas.winfo_height()-ph)//2
        if not (e.state & 1 and webcam_cfg['zoom']>100) and webcam_begin_drag(e.x,e.y,ox,oy,pw/fw,ph/fh,fw,fh):
            canvas.grab_set()
            canvas.preview_dragging = True
        elif webcam_cfg['zoom']>100 and ox<=e.x<ox+pw and oy<=e.y<oy+ph:
            pan_start=(e.x,e.y,webcam_cfg['pan_x'],webcam_cfg['pan_y'],pw,ph)
            canvas.grab_set()
            canvas.preview_dragging = True
    def preview_move(e):
        canvas.hover_point=(e.x,e.y)
        if canvas.grab_current() != canvas: return
        if pan_start is not None:
            x,y,cx,cy,pw,ph=pan_start
            factor=webcam_cfg['zoom']/100
            half=.5/factor
            webcam_cfg.update(pan_x=max(half,min(1-half,cx-(e.x-x)/pw/factor)),pan_y=max(half,min(1-half,cy-(e.y-y)/ph/factor)))
        else: webcam_move_drag(e.x,e.y)
        # Coalesce mouse motion into a preview-only refresh. The regular
        # UI tick updates the desktop overlay independently.
        request_preview()
    def preview_release(e):
        nonlocal pan_start
        if canvas.grab_current() == canvas:
            if pan_start is not None:
                pan_start=None; webcam_save()
            else: webcam_end_drag()
            canvas.grab_release()
            canvas.preview_dragging = False
            canvas.drag_layer_cache = {}
            canvas.drag_camera_cache = None
            request_preview()
    canvas.bind('<ButtonPress-1>',preview_press)
    canvas.bind('<B1-Motion>',preview_move)
    canvas.bind('<ButtonRelease-1>',preview_release)
    tooltip_job = None
    tooltip_window = None
    def hide_preview_tooltip(event=None):
        nonlocal tooltip_job, tooltip_window
        if tooltip_job is not None:
            canvas.after_cancel(tooltip_job)
            tooltip_job = None
        if tooltip_window is not None:
            tooltip_window.destroy()
            tooltip_window = None
    def show_preview_tooltip():
        nonlocal tooltip_job, tooltip_window
        tooltip_job = None
        if canvas.grab_current() is not None: return
        tooltip_window = tk.Toplevel(win)
        tooltip_window.withdraw()
        tooltip_window.overrideredirect(True)
        tooltip_window.attributes('-topmost', True)
        tk.Label(tooltip_window, text='Scroll up and down to change size.\nLeft-click and drag to move around.', justify='left',
                 bg='#ffffe1', fg='black', relief='solid', borderwidth=1,
                 font=('Segoe UI', -px(12)), padx=px(6), pady=px(4)).pack()
        tooltip_window.update_idletasks()
        tx, ty = canvas.winfo_pointerxy()
        ml, mt, mr, mb = win32api.GetMonitorInfo(win32api.MonitorFromPoint((tx,ty),2))['Work']
        tw, th = tooltip_window.winfo_reqwidth(), tooltip_window.winfo_reqheight()
        tx = max(ml, min(tx + px(12), mr - tw))
        ty = ty + px(20) if ty + px(20) + th <= mb else max(mt, ty - th - px(4))
        tooltip_window.geometry(f'{tx:+d}{ty:+d}')
        tooltip_window.deiconify()
    def schedule_preview_tooltip(event=None):
        nonlocal tooltip_job
        hide_preview_tooltip()
        tooltip_job = canvas.after(650, show_preview_tooltip)
    canvas.bind('<Enter>', schedule_preview_tooltip, add='+')
    canvas.bind('<Leave>', hide_preview_tooltip, add='+')
    canvas.bind('<ButtonPress>', hide_preview_tooltip, add='+')
    canvas.bind('<ButtonPress-1>', hide_preview_tooltip, add='+')
    artpath=tk.StringVar(value=webcam_cfg['decoration'])
    ttk.Label(content,style='Webcam.TLabel',text='Decoration image').grid(row=5,column=0,sticky='w',padx=px(14))
    artbuttons_row=ttk.Frame(content); artbuttons_row.grid(row=5,column=1,columnspan=2,sticky='ew',padx=control_pad)
    artbuttons=ttk.Frame(artbuttons_row); artbuttons.pack(side='right')
    ttk.Entry(artbuttons_row,style='Webcam.TEntry',textvariable=artpath,state='readonly').pack(side='left',fill='x',expand=True,padx=(0,px(6)))
    def art_set(p):
        webcam_cfg.update(decoration=p,snapped=True); artpath.set(p); image_changed('decoration',p)
    def art_browse():
        p=filedialog.askopenfilename(parent=win,filetypes=[('Images','*.png *.bmp *.jpg *.jpeg *.webp'),('All files','*.*')])
        if p: art_set(os.path.normpath(p))
    ttk.Button(artbuttons,style='Webcam.TButton',text='Browse...',command=art_browse).pack(side='left',padx=(0,px(6)))
    ttk.Button(artbuttons,style='Webcam.TButton',text='X',width=3,command=lambda:art_set('')).pack(side='left')
    show_checks['decoration']=ttk.Checkbutton(artbuttons,style='Webcam.TCheckbutton',text='Show',variable=show_vars['decoration'],command=lambda:show_changed('decoration'))
    show_checks['decoration'].pack(side='left',padx=(px(6),0))
    sync_show_controls()
    field(6,'Decoration size (%)','decoration_scale',1,100)
    tied=tk.BooleanVar(value=webcam_cfg['tie'])
    def tie_changed():
        webcam_cfg['tie']=tied.get()
        if tied.get() and webcam_cfg['mask'] and webcam_cfg['decoration']:
            visible=webcam_cfg['mask_show'] or webcam_cfg['decoration_show']
            webcam_cfg.update(mask_show=visible,decoration_show=visible)
        sync_show_controls(); webcam_save(); request_preview()
    ttk.Checkbutton(content,style='Webcam.TCheckbutton',text='Tie decoration and mask images',variable=tied,command=tie_changed).grid(row=7,column=0,columnspan=3,sticky='w',padx=px(14))
    pos=tk.IntVar(value=webcam_cfg['position']); webcam_vars['position']=pos
    group=ttk.LabelFrame(content,style='Webcam.TLabelframe',text='Overlay position'); group.grid(row=8,column=0,columnspan=3,padx=px(14),pady=px(5))
    for i,label in enumerate(('Top left','Top','Top right','Middle left','Middle','Middle right','Bottom left','Bottom','Bottom right')):
        n=(2-i//3)*3+i%3+1
        ttk.Radiobutton(group,style='Webcam.TRadiobutton',text=label,variable=pos,value=n,command=lambda n=n:webcam_position(n)).grid(row=i//3,column=i%3,sticky='w',padx=px(8))
    for row,key in enumerate(('left','top','right','bottom'),9): field(row,key.title()+' offset (%)',key,0,100)
    enabled=tk.BooleanVar(value=webcam_cfg['enabled']); webcam_vars['enabled']=enabled
    def toggle():
        webcam_cfg['enabled']=enabled.get(); webcam_save()
        if tray_icon: tray_icon.update_menu()
    overlay_controls=ttk.Frame(content)
    overlay_controls.grid(row=1,column=2,sticky='e',padx=px(14))
    ttk.Checkbutton(overlay_controls,style='Webcam.TCheckbutton',text='Show overlay',variable=enabled,command=toggle).pack(side='left')
    def close():
        global webcam_dialog,webcam_vars
        hide_preview_tooltip()
        win.after_cancel(win._webcam_poll)
        if refresh_job is not None: win.after_cancel(refresh_job)
        if save_job is not None:
            win.after_cancel(save_job)
            flush_save()
        for hwnd,callback in wheel_callbacks:
            if win32gui.IsWindow(hwnd): ctypes.windll.comctl32.RemoveWindowSubclass(hwnd,callback,1)
        webcam_dialog=None; webcam_vars={}; win.destroy()
    def restore():
        global webcam_full, webcam_resize_anchor
        webcam_resize_anchor = None
        nonlocal syncing_sizes
        webcam_full=False
        webcam_cfg.update(zoom=100,pan_x=.5,pan_y=.5,hover_color='#FFFF00')
        webcam_vars['zoom'].set(100)
        webcam_vars['fade'].set(750)
        swatch.configure(bg=webcam_cfg['hover_color'])
        webcam_preview_hover(canvas)
        syncing_sizes=True
        try:
            for key,value in dict(size=100,mask_scale=100,decoration_scale=100,left=0,top=0,right=2,bottom=2).items(): webcam_vars[key].set(value)
        finally:
            syncing_sizes=False
        clamp_mask_position(); request_preview()
        webcam_position(3)
        webcam_cfg.update(mask_show=False,decoration_show=False)
        tied.set(True); tie_changed()
        enabled.set(True); toggle()
    footer=ttk.Frame(content); footer.grid(row=14,column=0,columnspan=3,sticky='e',padx=control_pad,pady=px(8))
    ttk.Button(footer,style='Webcam.TButton',text='Restore defaults',command=restore).pack(side='left',padx=px(5))
    ttk.Button(footer,style='Webcam.TButton',text='Close',command=close).pack(side='left',padx=(px(5),0))
    # Insert zoom above overlay size.
    for widget in content.grid_slaves():
        row=int(widget.grid_info()['row'])
        if row>=2: widget.grid_configure(row=row+1)
    field(2,'Webcam zoom (%)','zoom',100,500)
    for widget in content.grid_slaves():
        row=int(widget.grid_info()['row'])
        if row>=2: widget.grid_configure(row=row+1)
    field(2,'Fade speed (ms)','fade',0,1000)
    ttk.Label(overlay_controls,style='Webcam.TLabel',text='Selection color').pack(side='left',padx=(px(12),px(6)))
    swatch=tk.Frame(overlay_controls,width=px(20),height=px(20),bg=webcam_cfg['hover_color'],relief='solid',borderwidth=1,cursor='hand2')
    swatch.pack(side='left')
    swatch.pack_propagate(False)
    def pick_hover_color(event=None):
        color=choose_indicator_color(win,webcam_cfg['hover_color'])
        if color:
            webcam_cfg['hover_color']=color
            swatch.configure(bg=color)
            webcam_save()
            webcam_preview_hover(canvas)
    swatch.bind('<Button-1>',pick_hover_color)
    win.protocol('WM_DELETE_WINDOW',close); win.bind('<Escape>',lambda e:close())
    content.columnconfigure(1,weight=1)
    win.update_idletasks()
    for widget in content.grid_slaves():
        if 1 <= int(widget.grid_info()["row"]) <= 16:
            widget.grid_configure(pady=px(2))
    win.update_idletasks()
    def preview_ratio():
        frame = webcam_frame if webcam_cfg['device'] > 0 and webcam_frame is not None else webcam_placeholder
        return frame.shape[0]/frame.shape[1] if frame is not None else 9/16
    def fit_preview():
        # Measure the grid without the preview imposing its previous width.
        canvas.configure(width=1,height=1)
        content.update_idletasks()
        inner=max(preview_w,content.winfo_reqwidth()-2*control_pad)
        canvas.configure(width=inner,height=max(1,round(inner*preview_ratio())))
        content.update_idletasks()
        return content.winfo_reqwidth(),content.winfo_reqheight()
    fit_preview()
    win.update_idletasks()
    width,height=content.winfo_reqwidth(),content.winfo_reqheight()
    # Measure native non-client height before showing the dialog.
    win.attributes('-alpha', 0.0)
    win.geometry(f"{width}x{min(height, max(1,b-t-px(40)))}")
    win.deiconify(); win.update_idletasks()
    hwnd=win32gui.GetAncestor(win.winfo_id(),win32con.GA_ROOT)
    outer=win32gui.GetWindowRect(hwnd)
    chrome=max(0,outer[3]-outer[1]-win.winfo_height())
    win.withdraw()
    available=max(1,b-t-chrome-px(4))
    visible_height=min(height,available)
    viewport.configure(width=width,height=visible_height,scrollregion=(0,0,width,height),yscrollincrement=px(16))
    viewport.itemconfigure(content_id,width=width,height=height)
    viewport.pack(side='left',fill='both',expand=True)
    def scroll_dialog(event):
        if event.widget is canvas or isinstance(event.widget,(ttk.Combobox,ttk.Spinbox)):
            return
        viewport.yview_scroll(-int(event.delta/120) if abs(event.delta)>=120 else (-1 if event.delta>0 else 1),'units')
        return 'break'
    win.bind('<MouseWheel>',scroll_dialog,add='+')
    def resize_dialog():
        win.update_idletasks()
        w,h=fit_preview()
        visible=min(h,available)
        viewport.configure(width=w,height=visible,scrollregion=(0,0,w,h))
        viewport.itemconfigure(content_id,width=w,height=h)
        if h>visible:
            scrollbar.pack(side='right',fill='y')
            w+=scrollbar.winfo_reqwidth()
        else:
            scrollbar.pack_forget()
            viewport.yview_moveto(0)
        win.minsize(w,visible); win.maxsize(w,visible)
        win.geometry(f'{w}x{visible}')
        request_preview()
    def check_preview_ratio():
        if webcam_dialog is not win: return
        ratio=preview_ratio()
        if abs(ratio-getattr(canvas,'layout_ratio',0))>0.001:
            canvas.layout_ratio=ratio
            resize_dialog()
        win.after(250,check_preview_ratio)
    win._bsr_theme_reflow = resize_dialog
    resize_dialog()
    center_dialog(win, (x, y))
    raise_dialog(win)
    poll()
    canvas.layout_ratio=preview_ratio()
    win.after(250,check_preview_ratio)


about_window = None


def application_version():
    import re
    # The compiled executable carries the same version resource used at build time.
    if getattr(sys, "frozen", False):
        try:
            info = win32api.GetFileVersionInfo(sys.executable, "\\")
            parts = [info["FileVersionMS"] >> 16, info["FileVersionMS"] & 0xffff,
                     info["FileVersionLS"] >> 16, info["FileVersionLS"] & 0xffff]
            return ".".join(map(str, parts[:3] if parts[3] == 0 else parts))
        except Exception:
            pass
    try:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "version_info.txt")
        with open(path, encoding="utf-8-sig") as f:
            match = re.search(r"filevers\s*=\s*\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)", f.read())
        if match:
            parts = list(map(int, match.groups()))
            return ".".join(map(str, parts[:3] if parts[3] == 0 else parts))
    except OSError:
        pass
    return "Unknown"


def open_about():
    global about_window
    import webbrowser
    if about_window is not None and about_window.winfo_exists():
        raise_dialog(about_window)
        return
    win = about_window = tk.Toplevel(ui_root)
    win.withdraw()
    win.title("About Brilliant Screen Recorder")
    win.resizable(False, False)
    x, y = win32gui.GetCursorPos()
    def px(n): return scaled_indicator_diameter(n, x, y)
    font = ("Segoe UI", -px(12))
    tk.Label(win, text="Brilliant Screen Recorder", font=("Segoe UI", -px(16), "bold")).pack(padx=px(20), pady=(px(18), px(4)))
    tk.Label(win, text="Version " + application_version(), font=font).pack(pady=(0, px(6)))
    tk.Label(win, text="Written by Gal Shemesh (PacketLauncher)", font=font).pack(padx=px(18))
    link2 = tk.Label(win, text="galshemesh.itch.io", font=("Segoe UI", -px(12), "underline"), fg="#0066cc", cursor="hand2", takefocus=True)
    link2.pack(pady=(px(5), px(0)))
    def open_link2(event=None):
        webbrowser.open("https://galshemesh.itch.io")
    link2.bind("<Button-1>", open_link2)
    link2.bind("<Return>", open_link2)
    link = tk.Label(win, text="github.com/packetlauncher", font=("Segoe UI", -px(12), "underline"), fg="#0066cc", cursor="hand2", takefocus=True)
    link.pack(pady=(px(0), 30))
    def open_link(event=None):
        webbrowser.open("https://github.com/packetlauncher")
    link.bind("<Button-1>", open_link)
    link.bind("<Return>", open_link)
    def close(event=None):
        win.destroy()
    ok = tk.Button(win, text="OK", font=font, width=14, command=close)
    ok.pack(pady=(0, px(18)))
    win.bind("<Escape>", close)
    ok.bind("<Return>", close)
    win.update_idletasks()
    win.geometry(f"{max(px(350), win.winfo_reqwidth() + px(30))}x{win.winfo_reqheight()}")
    center_dialog(win, (x, y))
    raise_dialog(win)
    ok.focus_set()


# Keystrokes overlay (logical dimensions at 96 DPI).
from PIL import ImageFont, ImageFilter
import math
import tkinter.font as tkfont
import winreg

key_defaults = dict(enabled=False, key_size=34, color='#EEEEEE', outline=True, outline_color='#555555',
    shadow=True, direction=135, distance=10, opacity=50, blur=5, font='Arial',
    style='Bold', font_size=16, alignment=7, margin=3, position=2,
    fade=100, duration=1500, sound='', play_sound=False, volume=100,
    left=0, top=0, right=0, bottom=5)
key_cfg = key_defaults.copy()
key_path = os.path.join(os.path.dirname(settings_path), 'keystrokes_overlay.json')
try:
    with open(key_path, encoding='utf-8') as f:
        saved = json.load(f)
        key_cfg.update({k:v for k,v in saved.items() if k in key_defaults})
        if saved.get('animation') == 'Instant': key_cfg['fade'] = 0
except (OSError, ValueError): pass
if key_cfg['sound']:
    key_cfg['sound'] = os.path.normpath(key_cfg['sound'])
key_cfg['fade'] = max(0, min(1000, key_cfg['fade']))
key_hwnd = None
key_dialog = None
key_vars = {}
key_events = queue.SimpleQueue()
key_labels = []
key_expiry = 0
key_held = set()
key_birth = {}
key_modifiers = ('Ctrl', 'Alt', 'Shift', 'Win')
key_render_cache = (None, None)
key_last_draw = None
key_sound_queue = queue.Queue(maxsize=1)

def key_save():
    os.makedirs(os.path.dirname(key_path), exist_ok=True)
    with open(key_path,'w',encoding='utf-8') as f: json.dump(key_cfg,f,indent=2)

def key_position(n):
    if not application_enabled: return
    key_cfg['position'] = n
    if 'position' in key_vars: key_vars['position'].set(n)
    key_save()

def key_hide():
    global key_last_draw, key_expiry
    key_expiry = 0
    key_held.clear(); key_birth.clear()
    key_labels.clear()
    key_last_draw = None
    if key_hwnd: win32gui.ShowWindow(key_hwnd,win32con.SW_HIDE)

def key_toggle():
    key_cfg['enabled'] = not key_cfg['enabled']
    if not key_cfg['enabled']: key_hide()
    while True:
        try: key_events.get_nowait()
        except queue.Empty: break
    key_save()
    if tray_icon: tray_icon.update_menu()

def key_name(vk, scan, flags):
    names={8:'Backspace',9:'Tab',13:'Enter',16:'Shift',17:'Ctrl',18:'Alt',19:'Pause',20:'Caps Lock',27:'Esc',32:'Space',33:'Page Up',34:'Page Down',35:'End',36:'Home',37:'←',38:'↑',39:'→',40:'↓',44:'Print Screen',45:'Insert',46:'Delete',91:'Win',92:'Win',93:'Menu',144:'Num Lock',145:'Scroll Lock',160:'Shift',161:'Shift',162:'Ctrl',163:'Ctrl',164:'Alt',165:'Alt',106:'Num *',107:'Num +',109:'Num −',110:'Num .',111:'Num /'}
    if vk in names: return names[vk]
    if 112<=vk<=135: return 'F'+str(vk-111)
    if 96<=vk<=105: return 'Num '+str(vk-96)
    if 48<=vk<=57 or 65<=vk<=90: return chr(vk)
    buf=ctypes.create_unicode_buffer(128)
    if ctypes.windll.user32.GetKeyNameTextW((scan<<16)|((flags&1)<<24),buf,128): return buf.value
    return 'Key '+str(vk)

key_sound_cache = None
key_sound_cache_lock = threading.Lock()

def key_decode_sound(path,stop=None):
    global key_sound_cache
    stat=os.stat(path)
    cache_key=(os.path.abspath(path),stat.st_mtime_ns,stat.st_size)
    with key_sound_cache_lock:
        if key_sound_cache is not None and key_sound_cache[0]==cache_key:
            return key_sound_cache[1]
    try:
        with wave.open(path,'rb') as f:
            width=f.getsampwidth(); channels=f.getnchannels(); rate=f.getframerate(); data=f.readframes(f.getnframes())
    except (wave.Error, EOFError):
        # Decode compressed sound files (and non-PCM WAV) with the recorder's FFmpeg.
        if not (shutil.which('ffmpeg') or refresh_ffmpeg_path()):
            raise RuntimeError('FFmpeg is required for OGG, MP3 and non-PCM WAV sound effects.')
        width,channels,rate=2,2,44100
        proc=subprocess.Popen(['ffmpeg','-nostdin','-v','error','-i',path,'-vn','-f','s16le','-acodec','pcm_s16le','-ac',str(channels),'-ar',str(rate),'pipe:1'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,creationflags=subprocess.CREATE_NO_WINDOW)
        try:
            while True:
                if stop is not None and stop.is_set():
                    proc.kill(); proc.communicate(); return
                try:
                    data,errors=proc.communicate(timeout=0.05); break
                except subprocess.TimeoutExpired: pass
            if proc.returncode:
                raise RuntimeError(errors.decode('utf-8',errors='replace').strip() or 'Unable to decode sound effect.')
        finally:
            if proc.poll() is None: proc.kill(); proc.communicate()
    if stop is not None and stop.is_set(): return
    decoded=(width,channels,rate,data)
    with key_sound_cache_lock: key_sound_cache=(cache_key,decoded)
    return decoded

# Keep a silent, running output stream ready between sound effects.
key_audio_lock = threading.Lock()
key_audio_state_lock = threading.Lock()
key_audio_pa = None
key_audio_stream = None
key_audio_format = None
key_audio_data = b''
key_audio_offset = 0
key_audio_done = None

def key_audio_callback(in_data, frame_count, time_info, status):
    global key_audio_offset, key_audio_done
    width, channels, rate = key_audio_format
    size = frame_count * width * channels
    silence = b'\x80' if width == 1 else b'\x00'
    with key_audio_state_lock:
        block = key_audio_data[key_audio_offset:key_audio_offset+size]
        key_audio_offset += len(block)
        if key_audio_done is not None and key_audio_offset >= len(key_audio_data):
            key_audio_done.set()
            key_audio_done = None
    return (block + silence * (size-len(block)), pyaudio.paContinue)

def key_audio_close():
    global key_audio_pa, key_audio_stream, key_audio_format, key_audio_data, key_audio_offset, key_audio_done
    with key_audio_lock:
        if key_audio_stream is not None:
            key_audio_stream.close()
            key_audio_stream = None
        if key_audio_pa is not None:
            key_audio_pa.terminate()
            key_audio_pa = None
        with key_audio_state_lock:
            if key_audio_done is not None: key_audio_done.set()
            key_audio_done = None; key_audio_data = b''; key_audio_offset = 0
        key_audio_format = None

def key_audio_prepare(fmt):
    # Caller holds key_audio_lock; callback never acquires that lock.
    global key_audio_pa, key_audio_stream, key_audio_format, key_audio_data, key_audio_offset, key_audio_done
    if key_audio_stream is not None and key_audio_format == fmt and key_audio_stream.is_active(): return
    if key_audio_stream is not None:
        key_audio_stream.close(); key_audio_stream = None
    with key_audio_state_lock:
        if key_audio_done is not None: key_audio_done.set()
        key_audio_done = None; key_audio_data = b''; key_audio_offset = 0
    if key_audio_pa is None: key_audio_pa = pyaudio.PyAudio()
    width, channels, rate = fmt
    key_audio_format = fmt
    # Prefer WASAPI shared output, with the normal default device as fallback.
    options = []
    try:
        device = key_audio_pa.get_host_api_info_by_type(pyaudio.paWASAPI)['defaultOutputDevice']
        if device >= 0: options.append(dict(output_device_index=device))
    except Exception: pass
    options.append({})
    for option in options:
        try:
            key_audio_stream = key_audio_pa.open(format=key_audio_pa.get_format_from_width(width),
                channels=channels, rate=rate, output=True, frames_per_buffer=256,
                stream_callback=key_audio_callback, **option)
            return
        except Exception as error: last_error = error
    raise last_error

def key_preload_sound(path):
    if not path: return
    try:
        decoded = key_decode_sound(path)
        with key_audio_lock:
            if path == key_cfg['sound']: key_audio_prepare(decoded[:3])
    except Exception: pass  # Playback reports errors if the user tests the file.

def key_play_sound(path,volume,stop=None):
    global key_audio_data, key_audio_offset, key_audio_done
    decoded=key_decode_sound(path,stop)
    if decoded is None or (stop is not None and stop.is_set()): return
    width,channels,rate,data=decoded
    if volume==100: pass
    elif width==1:
        a=np.frombuffer(data,np.uint8).astype(np.float32)-128
        data=(np.clip(a*volume/100,-128,127)+128).astype(np.uint8).tobytes()
    elif width in (2,4):
        dtype=np.dtype('<i'+str(width)); a=np.frombuffer(data,dtype).astype(np.float64); lim=np.iinfo(dtype)
        data=np.clip(a*volume/100,lim.min,lim.max).astype(dtype).tobytes()
    elif width==3:
        a=np.frombuffer(data,np.uint8).reshape(-1,3).astype(np.int32); v=a[:,0]|(a[:,1]<<8)|(a[:,2]<<16); v=(v^0x800000)-0x800000
        v=np.clip(v.astype(np.float64)*volume/100,-8388608,8388607).astype(np.int32)
        data=np.stack([v&255,(v>>8)&255,(v>>16)&255],axis=1).astype(np.uint8).tobytes()
    done = threading.Event()
    with key_audio_lock:
        key_audio_prepare((width,channels,rate))
        if stop is not None and stop.is_set(): return
        with key_audio_state_lock:
            if key_audio_done is not None: key_audio_done.set()
            key_audio_data = data; key_audio_offset = 0; key_audio_done = done
    # Keystrokes return immediately; preview waits so its Stop button works.
    if stop is not None:
        while not done.wait(.01):
            if stop.is_set():
                with key_audio_state_lock:
                    if key_audio_done is done:
                        key_audio_data = b''; key_audio_offset = 0; key_audio_done = None
                        done.set()
                break

def key_sound_worker():
    while True:
        path,volume=key_sound_queue.get()
        try: key_play_sound(path,volume)
        except Exception as e: print("Keystrokes overlay sound:",e)

def key_font(cfg, scale):
    size=max(1,round(cfg['font_size']*scale*96/72))
    family=cfg['font'].casefold(); style=cfg['style'].casefold()
    candidates=[]
    # Match the actual face metadata, not substrings in registry display names.
    try:
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE,r'SOFTWARE\Microsoft\Windows NT\CurrentVersion\Fonts') as reg:
            for i in range(winreg.QueryInfoKey(reg)[1]):
                name,path,_=winreg.EnumValue(reg,i)
                if not name.casefold().startswith(family): continue
                try:
                    face=ImageFont.truetype(os.path.join(os.environ.get('WINDIR',r'C:\Windows'),'Fonts',path),size)
                    actual,variant=map(str.casefold,face.getname())
                    if actual!=family: continue
                    bold='bold' in variant; italic='italic' in variant or 'oblique' in variant
                    score=10*(bold==('bold' in style))+10*(italic==('italic' in style))
                    if variant in ('regular','normal','book') and style=='regular': score+=2
                    candidates.append((score,path))
                except OSError: pass
    except OSError: pass
    if family=='arial':
        candidates.append((100,{'regular':'arial.ttf','bold':'arialbd.ttf','italic':'ariali.ttf','bold italic':'arialbi.ttf'}.get(style,'arial.ttf')))
    for _,path in sorted(candidates,reverse=True)+[(0,'arial.ttf')]:
        try: return ImageFont.truetype(os.path.join(os.environ.get('WINDIR',r'C:\Windows'),'Fonts',path),size)
        except OSError: pass
    return ImageFont.load_default(size=size)

def key_surface(labels,cfg,scale,max_width,individual=False):
    font=key_font(cfg,scale); margin=round(cfg['margin']*scale); gap=max(1,round(5*scale)); stroke=max(1,round(scale)) if cfg['outline'] else 0
    glyphs={}
    for label in labels:
        b=font.getbbox(label); ink=Image.new('L',(max(1,b[2]-b[0]),max(1,b[3]-b[1])))
        ImageDraw.Draw(ink).text((-b[0],-b[1]),label,font=font,fill=255)
        bounds=ink.getbbox(); glyphs[label]=ink.crop(bounds) if bounds else ink
    boxes=[(0,0,*glyphs[label].size) for label in labels]; height=max(round(cfg['key_size']*scale),max(b[3]-b[1] for b in boxes)+2*(margin+stroke)); widths=[max(height,b[2]-b[0]+2*(margin+stroke)+round(8*scale)) for b in boxes]
    # Wrap long sequences within the selected work area.
    rows=[]; row=[]; used=0
    for label,b,w in zip(labels,boxes,widths):
        if row and used+gap+w>max_width: rows.append(row); row=[]; used=0
        row.append((label,b,w)); used+=w+(gap if len(row)>1 else 0)
    if row: rows.append(row)
    rw=[sum(v[2] for v in row)+gap*(len(row)-1) for row in rows]; W=max(rw); H=len(rows)*height+(len(rows)-1)*gap
    blur=cfg['blur']*scale if cfg['shadow'] else 0; dist=cfg['distance']*scale if cfg['shadow'] else 0
    angle=math.radians(cfg['direction']); dx=round(math.sin(angle)*dist); dy=round(-math.cos(angle)*dist)
    pad=math.ceil(blur*3+abs(dx)+abs(dy))+2
    body=Image.new('RGBA',(W+2*pad,H+2*pad)); draw=ImageDraw.Draw(body); layers=[]
    for j,row in enumerate(rows):
        x=pad+(W-rw[j])//2; y=pad+j*(height+gap)
        for label,b,w in row:
            if individual:
                body=Image.new('RGBA',(W+2*pad,H+2*pad)); draw=ImageDraw.Draw(body)
            draw.rounded_rectangle((x,y,x+w-1,y+height-1),radius=round(4*scale),fill=cfg['color'],outline=cfg['outline_color'] if stroke else None,width=stroke)
            n=cfg['alignment']-1; col=n%3; r=2-n//3; tw=b[2]-b[0]; th=b[3]-b[1]; m=margin+stroke
            tx=[x+m,x+(w-tw)/2,x+w-m-tw][col]; ty=[y+m,y+(height-th)/2,y+height-m-th][r]
            rgb=tuple(int(cfg['color'][i:i+2],16) for i in (1,3,5)); fg='black' if sum(c*k for c,k in zip(rgb,(.299,.587,.114)))>145 else 'white'
            body.paste(fg,(round(tx),round(ty)),glyphs[label])
            if individual: layers.append(body)
            x+=w+gap
    if individual:
        result=[]
        for layer in layers:
            if cfg['shadow'] and cfg['opacity']:
                mask=Image.new('L',layer.size); mask.paste(layer.getchannel('A'),(dx,dy)); mask=mask.filter(ImageFilter.GaussianBlur(blur)) if blur else mask
                shadow=Image.new('RGBA',layer.size); shadow.putalpha(mask.point(lambda v:round(v*cfg['opacity']/100))); shadow.alpha_composite(layer); layer=shadow
            result.append(layer)
        return result,pad,W,H
    if cfg['shadow'] and cfg['opacity']:
        mask=Image.new('L',body.size); mask.paste(body.getchannel('A'),(dx,dy)); mask=mask.filter(ImageFilter.GaussianBlur(blur)) if blur else mask
        shadow=Image.new('RGBA',body.size); shadow.putalpha(mask.point(lambda v:round(v*cfg['opacity']/100))); shadow.alpha_composite(body); body=shadow
    return body,pad,W,H

def key_opacity(label,now,fade):
    birth,initial=key_birth[label]
    at=now if key_held else min(now,key_expiry)
    alpha=min(1.0,initial+max(0,at-birth)/fade) if fade else 1.0
    if not key_held and now>=key_expiry:
        alpha=max(0.0,alpha-(now-key_expiry)/fade) if fade else 0.0
    return alpha

def key_tick():
    global key_expiry,key_hwnd,key_render_cache,key_last_draw
    fade=key_cfg['fade']/1000
    while True:
        try: label,stamp,held,pressed=key_events.get_nowait()
        except queue.Empty: break
        if not key_cfg['enabled'] or not application_enabled: continue
        if pressed:
            previous={k:key_opacity(k,stamp,fade) for k in key_labels}
            modifiers=[m for m in key_modifiers if m in held]
            # Only the latest non-modifier may appear alongside held modifiers.
            if label not in key_modifiers:
                others=[label]
            else:
                others=[k for k in key_labels if k not in key_modifiers and k in held][-1:]
            key_labels[:]=modifiers+others
            key_birth.clear()
            key_birth.update({k:(stamp,(0.0 if k==label and k not in key_held else previous.get(k,0.0))) for k in key_labels})
        key_held.clear(); key_held.update(held)
        if not key_held and key_labels:
            key_expiry=max(stamp,max(birth+(1-initial)*fade for birth,initial in key_birth.values()))+key_cfg['duration']/1000
    if not application_enabled or not key_cfg['enabled'] or not key_labels:
        key_hide(); return
    now=time.monotonic()
    alphas=tuple(round(key_opacity(k,now,fade)*255) for k in key_labels)
    if not key_held and now>=key_expiry and not any(alphas): key_hide(); return
    l,t,r,b=overlay_monitor_info()['Work']; scale=scaled_indicator_diameter(96,(l+r)//2,(t+b)//2)/96
    cache=(tuple(key_labels),tuple(key_cfg.items()),scale,r-l)
    if cache!=key_render_cache[0]: key_render_cache=(cache,key_surface(key_labels,key_cfg,scale,max(1,r-l-round(60*scale)),individual=True))
    layers,pad,w,h=key_render_cache[1]; n=key_cfg['position']-1; col=n%3; row=2-n//3; hx=max(0,(r-l-w)/2); hy=max(0,(b-t-h)/2)
    x=round([l+hx*key_cfg['left']/100,l+hx,r-w-hx*key_cfg['right']/100][col])-pad
    y=round([t+hy*key_cfg['top']/100,t+hy,b-h-hy*key_cfg['bottom']/100][row])-pad
    if key_hwnd is None:
        wc=win32gui.WNDCLASS(); wc.hInstance=win32api.GetModuleHandle(None); wc.lpszClassName='BrilliantScreenRecorderKeys'; wc.lpfnWndProc=win32gui.DefWindowProc; win32gui.RegisterClass(wc)
        key_hwnd=win32gui.CreateWindowEx(0x080800A8,wc.lpszClassName,'',win32con.WS_POPUP,0,0,1,1,0,0,wc.hInstance,None)
    state=(id(layers),x,y,alphas)
    if state!=key_last_draw:
        im=Image.new('RGBA',layers[0].size)
        for layer,alpha in zip(layers,alphas):
            if not alpha: continue
            if alpha!=255:
                layer=layer.copy(); layer.putalpha(layer.getchannel('A').point(lambda v:round(v*alpha/255)))
            im.alpha_composite(layer)
        webcam_draw(im,x,y,1.0,hwnd=key_hwnd); key_last_draw=state
    win32gui.SetWindowPos(key_hwnd,win32con.HWND_TOPMOST,0,0,0,0,0x13)

def open_key_settings():
    global key_dialog,key_vars
    if key_dialog is not None:
        key_dialog.lift(); key_dialog.focus_force(); return
    win=tk.Toplevel(ui_root)
    win.withdraw()
    key_dialog=win; key_vars={}; win.title('Keystrokes overlay settings'); win.resizable(False,False)
    x,y=win32gui.GetCursorPos(); px=lambda n:scaled_indicator_diameter(n,x,y)
    style=ttk.Style(win)
    for kind in ('TLabel','TButton','TEntry','TCombobox','TSpinbox','TRadiobutton','TCheckbutton','TLabelframe.Label'):
        style.configure('Keys.'+kind,font=('Segoe UI',-px(13)))
    body=ttk.Frame(win); body.pack(side='top',fill='both',expand=True)
    viewport=tk.Canvas(body,highlightthickness=0,bg=win.cget('bg')); viewport.pack(side='left',fill='both',expand=True)
    content=ttk.Frame(viewport,padding=px(8)); cid=viewport.create_window(0,0,anchor='nw',window=content)
    bar=ttk.Scrollbar(body,orient='vertical',command=viewport.yview); viewport.configure(yscrollcommand=bar.set)
    # Footer remains visible while the settings body scrolls.
    footer=ttk.Frame(win,padding=px(8)); footer.pack(side='bottom',fill='x')
    row=0; pending=None; numeric_ranges={}; native_controls=[]; poll_job=None; preview_job=None; layout_job=None; preload_job=None; sample_fade_job=None; sample_fade_start=None; sample_image=None
    def preload():
        nonlocal preload_job
        preload_job=None
        threading.Thread(target=key_preload_sound,args=(key_cfg['sound'],),daemon=True).start()
    def persist():
        nonlocal pending
        pending=None; key_save()
    def changed(k):
        nonlocal pending,preload_job
        try: value=key_vars[k].get()
        except tk.TclError: return
        if k in numeric_ranges:
            try: value=int(value)
            except (ValueError,TypeError): return
            if not numeric_ranges[k][0]<=value<=numeric_ranges[k][1]: return
        previous=key_cfg[k]
        key_cfg[k]=value
        if pending is not None: win.after_cancel(pending)
        pending=win.after(150,persist)
        if k=='shadow': update_shadow_state()
        if k=='sound':
            if preload_job is not None: win.after_cancel(preload_job)
            preload_job=win.after(250,preload)
        if k in visual_keys: request_sample()
        if k=='fade' and value!=previous: start_sample_fade()
        if k=='play_sound': update_volume_state()
    def var(k):
        if k not in key_vars:
            value=key_cfg[k]; v=(tk.StringVar if k in numeric_ranges else tk.BooleanVar if isinstance(value,bool) else tk.IntVar if isinstance(value,int) else tk.StringVar)(win,value=value); key_vars[k]=v; v.trace_add('write',lambda *_:changed(k))
        return key_vars[k]
    def label(parent,text): return ttk.Label(parent,text=text,style='Keys.TLabel')
    def check(parent,k,text): return ttk.Checkbutton(parent,text=text,variable=var(k),style='Keys.TCheckbutton')
    def line(text,indent=0):
        nonlocal row
        f=ttk.Frame(content); f.grid(row=row,column=0,columnspan=2,sticky='ew',pady=px(3),padx=(px(indent),0)); row+=1
        label(f,text).pack(side='left'); return f
    def separator():
        nonlocal row
        ttk.Separator(content,orient='horizontal').grid(row=row,column=0,columnspan=2,sticky='ew',pady=px(5)); row+=1
    def color(parent,k):
        holder=tk.Frame(parent,width=px(22),height=px(22)); holder.pack(side='right',padx=(px(4),0)); holder.pack_propagate(False)
        b=tk.Button(holder,bg=key_cfg[k],activebackground=key_cfg[k],relief='solid',bd=1)
        def pick():
            c=choose_indicator_color(win,key_cfg[k])
            if c: var(k).set(c)
        b.configure(command=pick); var(k).trace_add('write',lambda *_:b.configure(bg=var(k).get(),activebackground=var(k).get())); b.pack(fill='both',expand=True)
    def spin(parent,k,lo,hi,step=1):
        numeric_ranges[k]=(lo,hi); v=var(k)
        def valid(text): return not text or (text.isascii() and text.isdecimal() and len(text)<=10)
        entry=ttk.Spinbox(parent,from_=lo,to=hi,increment=step,textvariable=v,width=7,style='Keys.TSpinbox',validate='key',validatecommand=(win.register(valid),'%P'))
        def commit(event=None):
            try: value=int(entry.get()); value=max(lo,min(hi,value))
            except ValueError: value=key_cfg[k]
            v.set(value)
        entry.bind('<FocusOut>',commit); entry.bind('<Return>',lambda e:(commit(),'break')[1]); entry.pack(side='right')
        return entry
    slider_callbacks=[]
    def native_slider(parent,k,hi,step=1):
        holder=tk.Frame(parent,width=px(180),height=px(30)); holder.pack(side='left',fill='x',expand=True); holder.pack_propagate(False); holder.update_idletasks()
        hwnd=win32gui.CreateWindowEx(0,'msctls_trackbar32','',0x50010001,0,0,px(180),px(30),holder.winfo_id(),0,0,None)
        send=win32gui.SendMessage; send(hwnd,0x407,0,0); send(hwnd,0x408,1,hi//step); send(hwnd,0x414,max(1,hi//step//10),0); send(hwnd,0x417,0,1)
        holder.bind('<Configure>',lambda e:win32gui.MoveWindow(hwnd,0,0,e.width,e.height,True) if win32gui.IsWindow(hwnd) and win32gui.GetClientRect(hwnd)[2:]!=(e.width,e.height) else None)
        if k=='volume': numeric_ranges[k]=(0,hi)
        v=var(k); send(hwnd,0x405,1,round(int(v.get())/step)); native_controls.append((hwnd,k,step))
        value_label=None
        if k=='volume':
            value_label=spin(parent,k,0,hi,1)
        else:
            suffix=' ms' if k=='fade' else '%'
            value_label=ttk.Label(parent,text=str(v.get())+suffix,width=8,style='Keys.TLabel'); value_label.pack(side='right')
        def sync(*_):
            # Tcl write traces run newest first: read the variable itself,
            # not key_cfg, which the earlier trace has yet to update.
            try: value=int(v.get())
            except (tk.TclError,ValueError): return
            if not 0<=value<=hi: return
            position=round(value/step)
            if win32gui.IsWindow(hwnd) and send(hwnd,0x400,0,0)!=position:
                send(hwnd,0x405,1,position)
            if k!='volume': value_label.configure(text=str(value)+suffix)
        v.trace_add('write',sync)
        comctl=ctypes.windll.comctl32
        proc_type=ctypes.WINFUNCTYPE(ctypes.c_ssize_t,wintypes.HWND,wintypes.UINT,ctypes.c_size_t,ctypes.c_ssize_t,ctypes.c_size_t,ctypes.c_size_t)
        comctl.DefSubclassProc.argtypes=[wintypes.HWND,wintypes.UINT,ctypes.c_size_t,ctypes.c_ssize_t]; comctl.DefSubclassProc.restype=ctypes.c_ssize_t
        comctl.SetWindowSubclass.argtypes=[wintypes.HWND,proc_type,ctypes.c_size_t,ctypes.c_size_t]
        comctl.RemoveWindowSubclass.argtypes=[wintypes.HWND,proc_type,ctypes.c_size_t]
        dragging = False
        drag_offset = 0
        def drag_position(h, x):
            channel, thumb = wintypes.RECT(), wintypes.RECT()
            send(h,0x41A,0,ctypes.addressof(channel))
            send(h,0x419,0,ctypes.addressof(thumb))
            half = (thumb.right-thumb.left)/2
            left, right = channel.left+half, channel.right-half
            maximum = hi//step
            value = max(0,min(maximum,round((x-drag_offset-left)*maximum/max(1,right-left))))
            if value != send(h,0x400,0,0):
                send(h,0x405,1,value)
        @proc_type
        def wheel(h,msg,wp,lp,sid,ref):
            nonlocal dragging, drag_offset
            # Keep mouse tracking outside the native trackbar's modal loop.
            # Tk's normal polling can then update both views during dragging.
            if msg in (0x201,0x203):
                x=ctypes.c_short(lp & 0xffff).value
                thumb=wintypes.RECT()
                send(h,0x419,0,ctypes.addressof(thumb))
                drag_offset=x-(thumb.left+thumb.right)/2 if thumb.left<=x<thumb.right else 0
                win32gui.SetFocus(h)
                win32gui.SetCapture(h)
                dragging=True
                drag_position(h,x)
                return 0
            if msg==0x200 and dragging:
                drag_position(h,ctypes.c_short(lp & 0xffff).value)
                return 0
            if msg==0x202 and dragging:
                drag_position(h,ctypes.c_short(lp & 0xffff).value)
                dragging=False
                win32gui.ReleaseCapture()
                return 0
            if msg in (0x1f,0x215) and dragging:
                dragging=False
                if msg==0x1f and win32gui.GetCapture()==h: win32gui.ReleaseCapture()
            if msg==0x20A and k!='volume':
                delta=ctypes.c_short((wp>>16)&0xffff).value
                if delta and win32gui.IsWindowEnabled(h):
                    increment=100//step if k=='fade' else 1
                    value=send(h,0x400,0,0)+increment*(1 if delta>0 else -1)*max(1,abs(delta)//120)
                    send(h,0x405,1,max(0,min(hi//step,value)))
                return 0
            return comctl.DefSubclassProc(h,msg,wp,lp)
        slider_callbacks.append((hwnd,wheel)); comctl.SetWindowSubclass(hwnd,wheel,1,0)
        return hwnd,value_label
    def poll_native():
        nonlocal poll_job
        for hwnd,k,step in native_controls:
            if win32gui.IsWindow(hwnd):
                value=win32gui.SendMessage(hwnd,0x400,0,0)*step
                if k=='volume' and value==round(key_cfg[k]/step)*step: continue
                if value!=key_cfg[k]: var(k).set(value)
        poll_job=win.after(25,poll_native)
    def combo(parent,k,values,width=23):
        cb=ttk.Combobox(parent,textvariable=var(k),values=values,state='readonly',width=width,style='Keys.TCombobox')
        cb.pack(side='right')
        prefix=''; last=0.0
        def search(char,keysym,opened=False):
            nonlocal prefix,last
            if keysym=='BackSpace': prefix=prefix[:-1]
            elif char and char.isprintable():
                now=time.monotonic()
                prefix=(prefix if now-last<1.5 else '')+char.casefold(); last=now
            else: return False
            match=next((i for i,v in enumerate(values) if v.casefold().startswith(prefix)),None)
            if match is None and char and char.isprintable():
                prefix=char.casefold(); match=next((i for i,v in enumerate(values) if v.casefold().startswith(prefix)),None)
            if match is not None:
                if opened:
                    cb.tk.call(lb,'selection','clear',0,'end')
                    cb.tk.call(lb,'selection','set',match)
                    cb.tk.call(lb,'activate',match)
                    cb.tk.call(lb,'see',match)
                else: cb.current(match)
            return True
        lb=cb.tk.call('ttk::combobox::PopdownWindow',str(cb))+'.f.l'
        command=cb.register(lambda char,ks: 'break' if search(char,ks,True) else '')
        cb.tk.call('bind',lb,'<KeyPress>',f'if {{[{command} %A %K] eq "break"}} {{break}}')
        cb.bind('<KeyPress>',lambda e:'break' if search(e.char,e.keysym) else None)
        def reset_search():
            nonlocal prefix,last
            prefix=''; last=0.0
        cb.configure(postcommand=reset_search)
    visual_keys=('key_size','color','outline','outline_color','shadow','direction','distance','opacity','blur','font','style','font_size','alignment','margin')
    def anchors(k,text,parent=None):
        nonlocal row
        f=ttk.LabelFrame(parent or content,text=text,style='Keys.TLabelframe')
        if parent is None: f.grid(row=row,column=0,columnspan=2,pady=px(5)); row+=1
        else: f.pack(side='right' if k=='position' else 'left',padx=(px(6),0) if k=='position' else 0)
        for n in range(1,10):
            ttk.Radiobutton(f,text=('Bottom left','Bottom','Bottom right','Middle left','Middle','Middle right','Top left','Top','Top right')[n-1],variable=var(k),value=n,style='Keys.TRadiobutton').grid(row=2-(n-1)//3,column=(n-1)%3,padx=px(5),pady=px(2),sticky='w')
    sample_row=ttk.Frame(content); sample_row.grid(row=row,column=0,columnspan=2,sticky='ew',pady=(0,px(5))); row+=1
    sample=tk.Canvas(sample_row,height=px(76),width=px(76),highlightthickness=max(1,px(1)),highlightbackground="#888888",highlightcolor="#888888",bg=win.cget('bg')); sample.grid(row=0,column=0,sticky='nw',padx=(0,px(8))); sample_row.columnconfigure(0,weight=0); sample_item=sample.create_image(0,px(38),anchor='center')
    sample.bind('<Configure>',lambda e:sample.coords(sample_item,e.width//2,e.height//2))
    def paint_sample(alpha=1.0):
        if sample_image is None: return
        im=sample_image
        if alpha<1.0:
            im=im.copy()
            im.putalpha(im.getchannel('A').point(lambda v:round(v*alpha)))
        sample.photo=ImageTk.PhotoImage(im,master=win)
        sample.itemconfigure(sample_item,image=sample.photo)
        sample.coords(sample_item,sample.winfo_width()//2,sample.winfo_height()//2)
    def sample_fade_tick():
        nonlocal sample_fade_job,sample_fade_start
        sample_fade_job=None
        duration=key_cfg['fade']/1000
        alpha=min(1.0,(time.monotonic()-sample_fade_start)/duration) if duration else 1.0
        paint_sample(alpha)
        if alpha<1.0: sample_fade_job=win.after(16,sample_fade_tick)
        else: sample_fade_start=None
    def stop_sample_fade():
        nonlocal sample_fade_job,sample_fade_start
        if sample_fade_job is not None: win.after_cancel(sample_fade_job)
        sample_fade_job=None; sample_fade_start=None
        paint_sample()
    def start_sample_fade():
        nonlocal sample_fade_job,sample_fade_start
        if sample_fade_job is not None: win.after_cancel(sample_fade_job)
        sample_fade_job=None; sample_fade_start=None
        if not key_cfg['fade']:
            paint_sample(); return
        sample_fade_start=time.monotonic()
        paint_sample(0.0)
        sample_fade_job=win.after(16,sample_fade_tick)
    def render_sample():
        nonlocal preview_job,sample_image
        preview_job=None
        sample_image,pad,w,h=key_surface(['A'],key_cfg,px(96)/96,max(1,px(600)))
        # Preserve physical pixel size, including the shadow and current fade.
        duration=key_cfg['fade']/1000
        alpha=min(1.0,(time.monotonic()-sample_fade_start)/duration) if sample_fade_start is not None and duration else 1.0
        paint_sample(alpha)
    def request_sample():
        nonlocal preview_job
        if preview_job is None: preview_job=win.after(20,render_sample)
    def request_layout():
        nonlocal layout_job
        if layout_job is None: layout_job=win.after_idle(fit_layout)
    appearance=ttk.Frame(sample_row); appearance.grid(row=0,column=1,sticky='nw',padx=(0,px(12)))
    sample_row.columnconfigure(1,weight=1)
    for i,(k,text) in enumerate((('key_size','Key size'),('color','Key color'),('outline','Key outline'))):
        cell=ttk.Frame(appearance); cell.pack(fill='x',pady=(0,px(4)))
        if k=='outline': check(cell,k,text).pack(side='left',padx=(0,px(6)))
        else: label(cell,text).pack(side='left',padx=(0,px(6)))
        if k=='key_size': spin(cell,k,1,200)
        else: color(cell,'outline_color' if k=='outline' else k)
    shadow_panel=ttk.Frame(sample_row); shadow_panel.grid(row=0,column=2,sticky='ne')
    shadow_header=ttk.Frame(shadow_panel); shadow_header.grid(row=0,column=0,columnspan=4,sticky='ew',pady=(0,px(4)))
    check(shadow_header,'shadow','Key shadow').pack(side='left')
    # Match the first appearance row's height and vertical alignment.
    appearance.update_idletasks()
    shadow_panel.rowconfigure(0,minsize=appearance.winfo_children()[0].winfo_reqheight()+px(4))
    shadow_controls=[]; shadow_entries=[]
    for i,(k,text,lo,hi) in enumerate((('direction','Shadow direction (°)',0,360),('distance','Shadow distance',0,100),('opacity','Shadow opacity (%)',0,100),('blur','Shadow blur',0,50))):
        r=1+i//2; c=2*(i%2)
        caption=label(shadow_panel,text); caption.grid(row=r,column=c,sticky='w',padx=(px(8) if c else 0,px(4)),pady=px(2))
        cell=ttk.Frame(shadow_panel); cell.grid(row=r,column=c+1,sticky='e',pady=px(2))
        entry=spin(cell,k,lo,hi); entry.configure(width=4); shadow_controls.extend((caption,entry)); shadow_entries.append(entry)
    def update_shadow_state():
        state=['!disabled'] if key_cfg['shadow'] else ['disabled']
        for widget in shadow_controls: widget.state(state)
    update_shadow_state()
    separator()
    spin(line('On-screen time (ms)'),'duration',100,10000,100)
    native_slider(line('Fade speed (ms)'),'fade',1000,50)
    f=line(''); check(f,'play_sound','SFX').pack(side='left'); sound_entry=ttk.Entry(f,textvariable=var('sound'),width=13,style='Keys.TEntry'); sound_entry.pack(side='left',fill='x',expand=True,padx=px(4))
    def browse():
        path=filedialog.askopenfilename(parent=win,filetypes=[('Sound effects','*.wav *.ogg *.mp3'),('WAV','*.wav'),('OGG','*.ogg'),('MP3','*.mp3')]);
        if path: var('sound').set(os.path.normpath(path))
    test_stop=None; test_thread=None; test_job=None; test_errors=queue.SimpleQueue()
    def test_poll():
        nonlocal test_job,test_thread
        test_job=None
        if test_thread is not None and test_thread.is_alive():
            test_job=win.after(50,test_poll); return
        test_thread=None; test_button.configure(text='Play')
        try: error=test_errors.get_nowait()
        except queue.Empty: return
        messagebox.showerror('SFX',error,parent=win)
    def test_sound():
        nonlocal test_stop,test_thread,test_job
        if test_thread is not None:
            test_stop.set(); return
        path=key_cfg['sound']; volume=key_cfg['volume']
        if not path: return
        test_stop=threading.Event(); stop=test_stop
        def run():
            try: key_play_sound(path,volume,stop)
            except Exception as e: test_errors.put(str(e))
        test_thread=threading.Thread(target=run,daemon=True); test_thread.start()
        test_button.configure(text='Stop'); test_job=win.after(50,test_poll)
    test_button=ttk.Button(f,text='Play',command=test_sound,style='Keys.TButton',width=10); test_button.pack(side='right',padx=(px(4),0))
    def clear_sound():
        if test_stop is not None: test_stop.set()
        var('sound').set('')
    clear_button=ttk.Button(f,text='X',width=3,command=clear_sound,style='Keys.TButton'); clear_button.pack(side='right',padx=(px(6),0))
    browse_button=ttk.Button(f,text='Browse...',command=browse,style='Keys.TButton'); browse_button.pack(side='right')
    volume_row=line('Volume (%)'); volume_hwnd,volume_entry=native_slider(volume_row,'volume',1000,50)
    def update_volume_state():
        enabled=key_cfg['play_sound']
        state=['!disabled'] if enabled else ['disabled']
        for widget in (sound_entry,browse_button,clear_button,test_button,volume_row.winfo_children()[0],volume_entry):
            widget.state(state)
        win32gui.EnableWindow(volume_hwnd,enabled)
        if not enabled and test_stop is not None: test_stop.set()
    update_volume_state()
    preload()
    separator()
    font_labels=[label(content,text) for text in ('Font name','Font style')]
    font_label_width=max(widget.winfo_reqwidth() for widget in font_labels)+px(6)
    for widget in font_labels: widget.destroy()
    for text,k,values,other,caption,lo,hi in [('Font name','font',sorted(set(tkfont.families(win)),key=str.casefold),'font_size','Font size (pt)',6,96),('Font style','style',('Regular','Bold','Italic','Bold Italic'),'margin','Font margin',0,50)]:
        f=line(''); f.winfo_children()[0].destroy(); f.columnconfigure(1,weight=1)
        f.columnconfigure(0,minsize=font_label_width)
        label(f,text).grid(row=0,column=0,sticky='w',padx=(0,px(6)))
        left=ttk.Frame(f); left.grid(row=0,column=1,sticky='w'); combo(left,k,values,18)
        label(f,caption).grid(row=0,column=2,sticky='w',padx=(px(12),px(6)))
        right=ttk.Frame(f); right.grid(row=0,column=3,sticky='e'); spin(right,other,lo,hi)
    f=line(''); f.winfo_children()[0].destroy(); anchors('alignment','Font alignment',f); anchors('position','Overlay position',f)
    separator()
    offset_rows=[(k,line(k.title()+' offset (%)')) for k in ('left','top','right','bottom')]
    offset_label_width=max(f.winfo_children()[0].winfo_reqwidth() for k,f in offset_rows)
    for k,f in offset_rows:
        caption=f.winfo_children()[0]
        caption.pack_configure(padx=(0,offset_label_width-caption.winfo_reqwidth()))
        native_slider(f,k,100)
    poll_job=win.after(25,poll_native)
    def close():
        global key_dialog,key_vars
        if test_stop is not None: test_stop.set()
        if preload_job is not None: win.after_cancel(preload_job)
        if test_job is not None: win.after_cancel(test_job)
        if pending is not None: win.after_cancel(pending)
        if poll_job is not None: win.after_cancel(poll_job)
        if preview_job is not None: win.after_cancel(preview_job)
        if sample_fade_job is not None: win.after_cancel(sample_fade_job)
        if layout_job is not None: win.after_cancel(layout_job)
        for hwnd,callback in slider_callbacks:
            if win32gui.IsWindow(hwnd): ctypes.windll.comctl32.RemoveWindowSubclass(hwnd,callback,1)
        key_save(); key_dialog=None; key_vars={}; win.destroy()
    def restore():
        for k,v in key_defaults.items():
            if k in key_vars and k!='sound': key_vars[k].set(v)
    ttk.Button(footer,text='Close',command=close,style='Keys.TButton').pack(side='right'); ttk.Button(footer,text='Restore defaults',command=restore,style='Keys.TButton').pack(side='right',padx=px(5))
    win.protocol('WM_DELETE_WINDOW',close); win.bind('<Escape>',lambda e:close()); win.bind('<Return>',lambda e:e.widget.invoke() if isinstance(e.widget,ttk.Button) else close())
    l,top,r,b=win32api.GetMonitorInfo(win32api.MonitorFromPoint((x,y),2))['Work']
    def fit_layout():
        nonlocal layout_job
        layout_job=None
        width=content.winfo_reqwidth(); full_height=content.winfo_reqheight()
        height=min(full_height,max(px(120),b-top-footer.winfo_reqheight()-px(55)))
        viewport.configure(width=width,height=height,scrollregion=(0,0,width,full_height))
        if height<full_height:
            if not bar.winfo_manager(): bar.pack(side='right',fill='y')
        else:
            bar.pack_forget(); viewport.yview_moveto(0)
    render_sample()
    win.update_idletasks()
    # Use the existing flexible middle gap without increasing the dialog width.
    original_width=content.winfo_reqwidth()
    for field_width in (6,5,4):
        for entry in shadow_entries: entry.configure(width=field_width)
        win.update_idletasks()
        if content.winfo_reqwidth()<=original_width: break
    win._bsr_theme_reflow = fit_layout
    fit_layout()
    content.bind('<Configure>',lambda e:viewport.configure(scrollregion=viewport.bbox('all')))
    win.bind('<MouseWheel>',lambda e:viewport.yview_scroll(-int(e.delta/120),'units') if not isinstance(e.widget,(ttk.Scale,ttk.Spinbox,ttk.Combobox)) else None)
    center_dialog(win,(x,y)); raise_dialog(win)


def toggle_keyboard_shortcuts():
    global keyboard_shortcuts_enabled
    keyboard_shortcuts_enabled = not keyboard_shortcuts_enabled
    if tray_icon: tray_icon.update_menu()


def toggle_application():
    global application_enabled, webcam_wanted, webcam_alpha, webcam_rect
    global webcam_transition, webcam_render_key, webcam_render_frame, webcam_last
    if recording or processing:
        messagebox.showinfo("Brilliant Screen Recorder", "The application can't be disabled when a recording is running / paused.", parent=ui_root)
        return
    if application_enabled:
        if selecting: finish_selection(False)
        application_enabled = False
        key_hide()
        for window in list(ui_root.winfo_children()):
            if isinstance(window, tk.Toplevel) and window not in outline_windows and window not in dim_windows:
                try:
                    handler = window.protocol("WM_DELETE_WINDOW")
                    if handler: window.tk.call(handler)
                    else: window.destroy()
                except tk.TclError: pass
        hide_previews()
        clear_clicks()
        show_outline(None)
        webcam_wanted = False
        webcam_alpha = 0.0
        webcam_outgoing.clear()
        for hwnd in webcam_fade_windows: win32gui.ShowWindow(hwnd, win32con.SW_HIDE)
        if webcam_hwnd: win32gui.ShowWindow(webcam_hwnd, win32con.SW_HIDE)
        webcam_rect = webcam_transition = webcam_render_key = webcam_render_frame = None
    else:
        application_enabled = True
        webcam_last = time.monotonic()
        if selected_area: show_outline(selected_area, "#FF0000")
    update_tray_visual()
    if tray_icon: tray_icon.update_menu()


def shortcut_action(action):
    def invoke():
        if application_enabled and keyboard_shortcuts_enabled:
            ui_queue.put(lambda: action() if application_enabled and keyboard_shortcuts_enabled else None)
    return invoke


def main():

    global tray_icon, ui_root

    apply_menu_theme()
    ui_root = tk.Tk()
    ui_root.withdraw()
    configure_dialog_styles(dialog_dark())
    validate_storage_paths()
    from PIL import ImageTk
    # Keep the original solid-red artwork as the application icon.
    ui_root.application_icon = ImageTk.PhotoImage(create_tray_image(), master=ui_root)
    ui_root.iconphoto(True, ui_root.application_icon)
    tray_images.update({state: create_tray_image(state) for state in ("solid", "outline", "paused", "disabled")})
    ui_root.attributes("-topmost", False)
    for _ in range(4):
        window = tk.Toplevel(ui_root)
        window.withdraw()
        window.overrideredirect(True)
        window.configure(bg="#00FF00")
        window.update_idletasks()
        outline_windows.append(window)
    for color in ("black", "#00FF00"):
        dim = tk.Toplevel(ui_root)
        dim.withdraw()
        dim.overrideredirect(True)
        dim.configure(bg=color)
        dim.update_idletasks()
        dim_windows.append(dim)

    threading.Thread(target=webcam_capture, daemon=True).start()
    threading.Thread(target=key_sound_worker, daemon=True).start()
    if key_cfg['sound']: threading.Thread(target=key_preload_sound,args=(key_cfg['sound'],),daemon=True).start()
    def overlay_position_action(n):
        def action(icon, item):
            ui_queue.put(lambda: webcam_position(n))
        return action

    def overlay_position_checked(n):
        def checked(item):
            return webcam_cfg['position'] == n
        return checked

    def key_position_action(n):
        return lambda icon,item: ui_queue.put(lambda: key_position(n))
    def key_position_checked(n):
        return lambda item: key_cfg["position"]==n

    def monitor_items():
        def action(device):
            def invoke(icon,item): ui_queue.put(lambda: select_overlay_monitor(device))
            return invoke
        def checked(device):
            def test(item): return overlay_monitor_info()['Device'] == device
            return test
        for i in overlay_monitors():
            device=i['Device']; l,t,r,b=i['Monitor']
            label=f"{device.split('DISPLAY')[-1]} ({r-l} x {b-t})" + (" - Primary" if i['Flags'] & 1 else "")
            yield pystray.MenuItem("Monitor " + label, action(device), checked=checked(device))

    menu = pystray.Menu(

        pystray.MenuItem(
            "Select an area to record\tCtrl+Shift+W",
            lambda icon, item: select_window(), enabled=lambda item: application_enabled and not processing and not recording
        ),

        pystray.MenuItem(
            "Select full screen to record\tCtrl+Shift+F",
            lambda icon, item: select_full_screen(), enabled=lambda item: application_enabled and not processing and not recording
        ),

        pystray.MenuItem(
            "Start / Resume recording\tCtrl+Shift+R",
            lambda icon, item: start_recording(), enabled=lambda item: application_enabled and not processing and bool(selected_area)
        ),

        pystray.MenuItem(
            "Pause recording\tCtrl+Shift+P",
            lambda icon, item: toggle_pause(), enabled=lambda item: application_enabled and recording and not paused.is_set() and not processing and not stop_event.is_set()
        ),

        pystray.MenuItem(
            "Stop recording\tCtrl+Shift+S",
            lambda icon, item: stop_recording(), enabled=lambda item: application_enabled and recording and not processing and not stop_event.is_set()
        ),

        pystray.Menu.SEPARATOR,
        pystray.MenuItem("Capture mouse cursor", lambda icon, item: toggle_mouse_setting("capture"),
                         checked=lambda item: mouse_settings["capture"], enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Show mouse clicks", lambda icon, item: toggle_mouse_setting("indicators"),
                         checked=lambda item: mouse_settings["indicators"],
                         enabled=lambda item: application_enabled and not processing and mouse_settings["capture"]),
        pystray.MenuItem("Show mouse clicks when not recording", lambda icon, item: toggle_mouse_setting("idle_indicators"),
                         checked=lambda item: mouse_settings["idle_indicators"],
                         enabled=lambda item: application_enabled and not processing and mouse_settings["capture"] and mouse_settings["indicators"]),
        pystray.MenuItem("Mouse click settings...", lambda icon, item: ui_queue.put(open_mouse_settings),
                         enabled=lambda item: application_enabled and not processing and mouse_settings["capture"] and mouse_settings["indicators"]),
        pystray.Menu.SEPARATOR,

        pystray.MenuItem("Audio settings...", lambda icon, item: ui_queue.put(lambda: open_media_settings("Audio")), enabled=lambda item: application_enabled and not processing and not recording),
        pystray.MenuItem("Video settings...", lambda icon, item: ui_queue.put(lambda: open_media_settings("Video")), enabled=lambda item: application_enabled and not processing and not recording),
        pystray.MenuItem("Webcam overlay settings...", lambda icon, item: ui_queue.put(open_webcam_settings), enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Keystrokes overlay settings...", lambda icon,item: ui_queue.put(open_key_settings), enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Advanced settings...", lambda icon,item: ui_queue.put(open_additional_settings), enabled=lambda item: application_enabled and not processing and not recording),
        pystray.Menu.SEPARATOR,
        pystray.MenuItem("Webcam overlay position", pystray.Menu(
            *(pystray.MenuItem(
                f"{label}\tCtrl+Shift+{n}",
                overlay_position_action(n), checked=overlay_position_checked(n))
              for n, label in ((1, "Bottom left"), (2, "Bottom center"), (3, "Bottom right"),
                               (4, "Middle left"), (5, "Center"), (6, "Middle right"),
                               (7, "Top left"), (8, "Top center"), (9, "Top right")))
        ), enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Keystrokes overlay position", pystray.Menu(
            *(pystray.MenuItem(f"{label}\tCtrl+Alt+Shift+{n}",
                key_position_action(n), checked=key_position_checked(n))
              for n,label in ((1,"Bottom left"),(2,"Bottom center"),(3,"Bottom right"),(4,"Middle left"),(5,"Center"),(6,"Middle right"),(7,"Top left"),(8,"Top center"),(9,"Top right")))
        ), enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Overlays monitor...", pystray.Menu(monitor_items), enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Show webcam overlay", lambda icon, item: ui_queue.put(webcam_toggle_overlay),
                         checked=lambda item: bool(webcam_cfg['enabled']), enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Show keystrokes overlay", lambda icon,item: ui_queue.put(key_toggle), checked=lambda item: key_cfg["enabled"], enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Toggle overlay", lambda icon, item: ui_queue.put(webcam_toggle_overlay),
                         default=True, visible=False, enabled=lambda item: application_enabled and not processing),
        pystray.Menu.SEPARATOR,
        pystray.MenuItem("Enable keyboard shortcuts", lambda icon, item: ui_queue.put(toggle_keyboard_shortcuts),
                         checked=lambda item: keyboard_shortcuts_enabled, enabled=lambda item: application_enabled and not processing),
        pystray.MenuItem("Enable application",
                         lambda icon, item: ui_queue.put(toggle_application), checked=lambda item: application_enabled),
        pystray.Menu.SEPARATOR,
        pystray.MenuItem("About", lambda icon, item: ui_queue.put(open_about), enabled=lambda item: not processing),
        pystray.MenuItem(
            "Exit",
            exit_program
        )
    )

    class BrilliantScreenRecorderTrayIcon(pystray.Icon):
        def _on_notify(self, wparam, lparam):
            # pystray's Win32 backend handles right clicks in _on_notify.
            # Intercept that event rather than relying on a _show_menu hook.
            if (int(lparam) & 0xffff) in (0x0205, 0x007b):
                self._show_menu()
                return 0
            return super()._on_notify(wparam, lparam)

        def _show_menu(self):
            apply_menu_theme(getattr(self, "_menu_hwnd", None) or self._hwnd)
            self.update_menu()
            if not self._menu_handle:
                return
            hmenu, descriptors = self._menu_handle
            x, y = win32gui.GetCursorPos()
            info = win32api.GetMonitorInfo(win32api.MonitorFromPoint((x, y), 2))
            l, t, r, b = info['Work']
            ml, mt, mr, mb = info['Monitor']
            # Prefer the edge containing the cursor, then the largest inset.
            edges = [(t-mt, 'top'), (mb-b, 'bottom'),
                     (l-ml, 'left'), (mr-r, 'right')]
            edge = ('top' if y < t else 'bottom' if y >= b else
                    'left' if x < l else 'right' if x >= r else
                    max(edges)[1] if max(edges)[0] > 0 else 'bottom')
            x = max(l+1, min(x, r-1))
            y = max(t+1, min(y, b-1))
            flags = 0x0100 | 0x0002
            if edge in ('top', 'bottom'):
                y = t if edge == 'top' else b
                if edge == 'bottom':
                    flags |= 0x0020
                if x > (l+r)//2:
                    flags |= 0x0008
            else:
                x = l if edge == 'left' else r
                if edge == 'right':
                    flags |= 0x0008
                if y > (t+b)//2:
                    flags |= 0x0020
            win32gui.SetForegroundWindow(self._hwnd)
            try:
                # Use the native backend menu owner and pointer-sized handles.
                # The notification window is not the dedicated menu window.
                owner = getattr(self, "_menu_hwnd", None) or self._hwnd
                track = ctypes.windll.user32.TrackPopupMenuEx
                track.argtypes = [wintypes.HMENU, wintypes.UINT, ctypes.c_int, ctypes.c_int, wintypes.HWND, ctypes.c_void_p]
                track.restype = wintypes.UINT
                index = track(hmenu, flags, x, y, owner, None)
            finally:
                win32gui.PostMessage(self._hwnd, win32con.WM_NULL, 0, 0)
            if 0 < index <= len(descriptors):
                descriptors[index - 1](self)

    tray_icon = BrilliantScreenRecorderTrayIcon(
        "BrilliantScreenRecorder",
        tray_images["outline"],
        "Brilliant Screen Recorder",
        menu
    )

    # Global keyboard shortcuts
    hotkeys = GlobalHotKeys({
        "<ctrl>+<shift>+w": shortcut_action(begin_selection),
        "<ctrl>+<shift>+f": shortcut_action(begin_full_screen),
        "<ctrl>+<shift>+r": shortcut_action(begin_recording),
        "<ctrl>+<shift>+p": shortcut_action(toggle_pause_ui),
        "<ctrl>+<shift>+s": shortcut_action(stop_recording),
        "<esc>": lambda: ui_queue.put(lambda: finish_selection(False)) if selecting else shortcut_action(webcam_escape)(),
        **{f"<ctrl>+<shift>+{n}": shortcut_action(lambda n=n: webcam_position(n)) for n in range(1,10)},
        **{f"<ctrl>+<alt>+<shift>+{n}": shortcut_action(lambda n=n: key_position(n)) for n in range(1,10)}
    })

    # Read raw Windows keypad events before pynput canonicalizes them.
    # Shift can temporarily turn Num Lock digits into navigation keys.
    keypad_down = set()
    keypad_scan = {0x4F:1, 0x50:2, 0x51:3, 0x4B:4, 0x4C:5,
                   0x4D:6, 0x47:7, 0x48:8, 0x49:9}
    keys_down = {}
    def keypad_filter(msg, data):
        vk, scan = data.vkCode, data.scanCode
        identity=(vk,scan,data.flags&1)
        if msg in (0x101,0x105):
            label=keys_down.pop(identity,None)
            if label is not None and application_enabled and key_cfg['enabled']:
                key_events.put((label,time.monotonic(),tuple(dict.fromkeys(keys_down.values())),False))
        elif msg in (0x100,0x104) and identity not in keys_down:
            label=key_name(vk,scan,data.flags)
            keys_down[identity]=label
            if application_enabled and key_cfg['enabled']:
                key_events.put((label,time.monotonic(),tuple(dict.fromkeys(keys_down.values())),True))
                if key_cfg['play_sound'] and key_cfg['sound'] and key_cfg['volume']:
                    try: key_sound_queue.put_nowait((key_cfg['sound'],key_cfg['volume']))
                    except queue.Full: pass
        n = vk-0x60 if 0x61 <= vk <= 0x69 else None
        if n is None and not (data.flags & 1) and vk in (0x23,0x28,0x22,0x25,0x0C,0x27,0x24,0x26,0x21):
            n = keypad_scan.get(scan)
        if n is not None:
            if msg in (0x101,0x105):
                keypad_down.discard(n)
            elif msg in (0x100,0x104) and n not in keypad_down:
                keypad_down.add(n)
                if not (win32api.GetKeyState(0x90) & 1) and all(ctypes.windll.user32.GetAsyncKeyState(k) & 0x8000 for k in (0x11,0x10)):
                    if ctypes.windll.user32.GetAsyncKeyState(0x12)&0x8000:
                        shortcut_action(lambda n=n: key_position(n))()
                    else: shortcut_action(lambda n=n: webcam_position(n))()
        return True
    keypad_listener = Listener(win32_event_filter=keypad_filter)
    keypad_listener.start()
    hotkeys.start()
    click_listener = mouse.Listener(on_click=mouse_click)
    click_listener.start()

    print_startup()

    tray_thread = threading.Thread(target=tray_icon.run, daemon=True)
    tray_thread.start()
    ui_root.after(10 if webcam_wanted else 30, ui_tick)
    ui_root.after(0, poll_application_theme)
    ui_root.after(0, require_ffmpeg)
    ui_root.mainloop()
    webcam_stop.set()
    if key_hwnd: win32gui.DestroyWindow(key_hwnd)
    webcam_remove_zorder_hooks()
    for hwnd in webcam_fade_windows: win32gui.DestroyWindow(hwnd)
    if webcam_hwnd: win32gui.DestroyWindow(webcam_hwnd)
    hide_previews()
    ui_root.destroy()

    click_listener.stop()
    hotkeys.stop()
    keypad_listener.stop()
    key_audio_close()


if __name__ == "__main__":
    main()
