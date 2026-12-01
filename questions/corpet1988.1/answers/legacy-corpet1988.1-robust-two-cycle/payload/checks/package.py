"""Deterministic, isolated Palomar source archive and byte-level check."""
from pathlib import Path
from hashlib import sha256
import sys,zipfile
ROOT=Path(__file__).resolve().parents[1]
ARCHIVE=ROOT/'submission.zip'
MANIFEST=ROOT/'SHA256SUMS'
EXCLUDE={'submission.zip','SHA256SUMS'}
def paths():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
        and not any(x in {'.lake','__pycache__','.git'} for x in p.relative_to(ROOT).parts)
        and p.name not in EXCLUDE and p.suffix not in {'.aux','.log','.out','.pyc'}
        and p.name!='.gitignore')
files=paths()
manifest=''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n' for p in files)
if '--check' not in sys.argv:
    MANIFEST.write_text(manifest)
    with zipfile.ZipFile(ARCHIVE,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in files+[MANIFEST]:
            info=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o644 << 16
            z.writestr(info,p.read_bytes())
assert MANIFEST.read_text()==manifest
with zipfile.ZipFile(ARCHIVE) as z:
    assert z.namelist()==[p.relative_to(ROOT).as_posix() for p in files]+['SHA256SUMS']
    for p in files+[MANIFEST]:assert z.read(p.relative_to(ROOT).as_posix())==p.read_bytes()
print(f'{len(files)} source files; manifest and archive match byte-for-byte.')
print('ZIP SHA256:',sha256(ARCHIVE.read_bytes()).hexdigest())
