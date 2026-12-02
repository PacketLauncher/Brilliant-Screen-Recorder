@echo off

python -m PyInstaller --onefile --windowed --clean --name "Brilliant Screen Recorder" --icon="BrilliantScreenRecorder.ico" --version-file="version_info.txt" "BrilliantScreenRecorder.py"

if exist "Brilliant Screen Recorder.exe" del "Brilliant Screen Recorder.exe"

move "dist\Brilliant Screen Recorder.exe"



