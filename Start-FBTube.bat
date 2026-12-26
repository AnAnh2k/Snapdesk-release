@echo off
chcp 65001 >nul
title FBTube SQLite Server
cd /d "%~dp0"

set "PY_CMD="
where python >nul 2>nul && (
  python -c "import sqlite3, sys; assert sys.version_info >= (3,8)" >nul 2>nul && set "PY_CMD=python"
)
if not defined PY_CMD (
  if exist "C:\Users\Admin\miniconda3\python.exe" (
    set "PY_CMD=C:\Users\Admin\miniconda3\python.exe"
  ) else (
    where py >nul 2>nul && set "PY_CMD=py"
  )
)

if not defined PY_CMD (
  echo [LOI] Khong tim thay Python. Vui long cai Python 3 de chay SQLite DB.
  pause
  exit /b 1
)

echo Dang khoi dong FBTube tai http://127.0.0.1:8765/ ...
echo (Giu cua so nay mo khi su dung. Dong cua so de tat server.)
"%PY_CMD%" "%~dp0fb-pip-server.py" --open
pause
