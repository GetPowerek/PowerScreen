# PowerScreen

PowerScreen to aplikacja dla systemu Windows do edycji zrzutów ekranu z GTA V oraz dodawania stylizowanych chatlogów.

## Budowanie plików EXE

Do zbudowania wersji do udostępniania potrzebny jest system Windows, Python 3.12, PyInstaller i Pillow. Zainstaluj narzędzia poleceniem:

```powershell
python -m pip install PyInstaller Pillow
```

W PowerShellu, w folderze projektu, uruchom odpowiedni skrypt:

```powershell
.\build.ps1
```

Zbuduje on `dist\PowerScreen.exe`. Wersję do tworzenia animacji GIF zbudujesz poleceniem:

```powershell
.\build_gif.ps1
```

Wynikiem będzie `dist\powerscreem_gif.exe`. Pliki EXE zawierają wymagane komponenty, w tym Python, Pillow, ikonę i logo aplikacji oraz polski słownik pisowni. Osoby korzystające z gotowego pliku nie muszą instalować Pythona ani kopiować folderów projektu.

Ustawienia programu są zapisywane osobno w `%APPDATA%\PowerScreen`. Przy pierwszym uruchomieniu istniejące ustawienia z `%APPDATA%\LSRP Screenshot Studio` zostaną przeniesione do nowego katalogu.

## Uruchamianie ze źródeł

```powershell
python app.py
```
