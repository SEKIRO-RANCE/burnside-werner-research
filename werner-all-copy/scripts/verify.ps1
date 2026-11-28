$ErrorActionPreference = 'Stop'
& python -B (Join-Path $PSScriptRoot 'verify.py') @args
exit $LASTEXITCODE
