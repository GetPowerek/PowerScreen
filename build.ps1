$ErrorActionPreference = 'Stop'

$ProjectRoot = [System.IO.Path]::GetFullPath($PSScriptRoot)
$BuildRoot = [System.IO.Path]::GetFullPath((Join-Path $ProjectRoot 'build'))
$DistRoot = [System.IO.Path]::GetFullPath((Join-Path $ProjectRoot 'dist'))
$ExePath = Join-Path $DistRoot 'PowerScreen.exe'
$ProjectPrefix = $ProjectRoot.TrimEnd('\') + '\'

if (-not $BuildRoot.StartsWith($ProjectPrefix, [System.StringComparison]::OrdinalIgnoreCase)) {
    throw 'Odmowa czyszczenia katalogu build poza projektem.'
}
if (-not (Test-Path (Join-Path $ProjectRoot 'app.py'))) { throw 'Brak app.py.' }
foreach ($RequiredFile in @('assets\PowerScreen.ico', 'assets\PowerScreen.png', 'spellcheck\pl_PL.aff', 'spellcheck\pl_PL.dic')) {
    if (-not (Test-Path (Join-Path $ProjectRoot $RequiredFile))) { throw "Brak wymaganego pliku: $RequiredFile" }
}

& python -c "import PyInstaller, PIL"
if ($LASTEXITCODE -ne 0) { throw 'Brakuje PyInstaller lub Pillow. Zainstaluj je w używanym Pythonie.' }

if (Test-Path $BuildRoot) { Remove-Item -LiteralPath $BuildRoot -Recurse -Force }
New-Item -ItemType Directory -Path $DistRoot -Force | Out-Null

Push-Location $ProjectRoot
try {
    & python -m PyInstaller `
        --noconfirm `
        --clean `
        --onefile `
        --windowed `
        --name PowerScreen `
        --icon (Join-Path $ProjectRoot 'assets\PowerScreen.ico') `
        --add-data "$ProjectRoot\spellcheck;spellcheck" `
        --add-data "$ProjectRoot\assets\PowerScreen.ico;assets" `
        --add-data "$ProjectRoot\assets\PowerScreen.png;assets" `
        --specpath (Join-Path $BuildRoot 'spec') `
        --workpath (Join-Path $BuildRoot 'work') `
        --distpath $DistRoot `
        'app.py'
    if ($LASTEXITCODE -ne 0) { throw "PyInstaller zakończył się kodem $LASTEXITCODE." }
} finally {
    Pop-Location
}

if (-not (Test-Path $ExePath)) { throw 'Build nie utworzył dist\PowerScreen.exe.' }
if ((Get-Item -LiteralPath $ExePath).Length -lt 10000000) { throw 'PowerScreen.exe jest nieoczekiwanie mały — build może być niekompletny.' }

if (Test-Path $BuildRoot) { Remove-Item -LiteralPath $BuildRoot -Recurse -Force }
$CacheRoot = [System.IO.Path]::GetFullPath((Join-Path $ProjectRoot '__pycache__'))
if ($CacheRoot.StartsWith($ProjectPrefix, [System.StringComparison]::OrdinalIgnoreCase) -and (Test-Path $CacheRoot)) {
    Remove-Item -LiteralPath $CacheRoot -Recurse -Force
}

foreach ($OldExe in @('LSRP-Screenshot-Studio.exe', 'PowerScreen_Updated.exe', 'PowerScreen_FontMenu.exe')) {
    $OldPath = Join-Path $DistRoot $OldExe
    if (Test-Path $OldPath) { Remove-Item -LiteralPath $OldPath -Force }
}

Write-Host "Gotowe: $ExePath"
