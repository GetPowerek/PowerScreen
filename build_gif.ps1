$ErrorActionPreference = 'Stop'

$ProjectRoot = [System.IO.Path]::GetFullPath($PSScriptRoot)
$BuildRoot = [System.IO.Path]::GetFullPath((Join-Path $ProjectRoot 'build_gif'))
$DistRoot = [System.IO.Path]::GetFullPath((Join-Path $ProjectRoot 'dist'))
$ExePath = Join-Path $DistRoot 'powerscreem_gif.exe'
$ProjectPrefix = $ProjectRoot.TrimEnd('\') + '\'

if (-not $BuildRoot.StartsWith($ProjectPrefix, [System.StringComparison]::OrdinalIgnoreCase)) { throw 'Odmowa czyszczenia katalogu build_gif poza projektem.' }
if (-not (Test-Path (Join-Path $ProjectRoot 'app_gif.py'))) { throw 'Brak app_gif.py.' }
foreach ($RequiredFile in @('assets\PowerScreen.ico', 'assets\PowerScreen.png', 'spellcheck\pl_PL.aff', 'spellcheck\pl_PL.dic')) {
    if (-not (Test-Path (Join-Path $ProjectRoot $RequiredFile))) { throw "Brak wymaganego pliku: $RequiredFile" }
}

& python -c "import PyInstaller, PIL, tkinterdnd2"
if ($LASTEXITCODE -ne 0) { throw 'Brakuje PyInstaller, Pillow lub tkinterdnd2.' }

if (Test-Path $BuildRoot) { Remove-Item -LiteralPath $BuildRoot -Recurse -Force }
New-Item -ItemType Directory -Path $DistRoot -Force | Out-Null

Push-Location $ProjectRoot
try {
    & python -m PyInstaller `
        --noconfirm `
        --clean `
        --onefile `
        --windowed `
        --name powerscreem_gif `
        --icon (Join-Path $ProjectRoot 'assets\PowerScreen.ico') `
        --collect-all tkinterdnd2 `
        --add-data "$ProjectRoot\spellcheck;spellcheck" `
        --add-data "$ProjectRoot\assets\PowerScreen.ico;assets" `
        --add-data "$ProjectRoot\assets\PowerScreen.png;assets" `
        --specpath (Join-Path $BuildRoot 'spec') `
        --workpath (Join-Path $BuildRoot 'work') `
        --distpath $DistRoot `
        'app_gif.py'
    if ($LASTEXITCODE -ne 0) { throw "PyInstaller zakończył się kodem $LASTEXITCODE." }
} finally { Pop-Location }

if (-not (Test-Path $ExePath)) { throw 'Build nie utworzył dist\powerscreem_gif.exe.' }
if ((Get-Item -LiteralPath $ExePath).Length -lt 10000000) { throw 'powerscreem_gif.exe jest nieoczekiwanie mały — build może być niekompletny.' }
if (Test-Path $BuildRoot) { Remove-Item -LiteralPath $BuildRoot -Recurse -Force }
Write-Host "Gotowe: $ExePath"
