#!/usr/bin/env python3
"""Build the deterministic source-and-paper Palomar handoff from this directory."""
from pathlib import Path
import hashlib
import json
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'palomar-submission.zip'
MANIFEST = ROOT / 'SHA256SUMS'
EXCLUDED_PARTS = {'.git', '.lake', '__pycache__', 'renders', 'rendered', 'build', 'tmp'}
EXCLUDED_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.pyc', '.png', '.jpg', '.jpeg', '.synctex.gz'}
EXCLUDED_NAMES = {ARCHIVE.name, ARCHIVE.name + '.sha256', MANIFEST.name}

def selected_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and not set(p.relative_to(ROOT).parts) & EXCLUDED_PARTS
                  and p.name not in EXCLUDED_NAMES
                  and p.suffix not in EXCLUDED_SUFFIXES
                  and not p.name.endswith('.synctex.gz'))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def build():
    files = selected_files()
    MANIFEST.write_text(''.join(f'{sha(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n' for p in files))
    files = sorted(files + [MANIFEST])
    with zipfile.ZipFile(ARCHIVE, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files:
            name = ROOT.name + '/' + p.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo(name, date_time=(2026, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    digest = sha(ARCHIVE.read_bytes())
    ARCHIVE.with_suffix('.zip.sha256').write_text(f'{digest}  {ARCHIVE.name}\n')
    verify()
    print(json.dumps({'archive': ARCHIVE.name, 'files': len(files), 'bytes': ARCHIVE.stat().st_size, 'sha256': digest}))

def verify():
    files = selected_files()
    expected = ''.join(f'{sha(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n' for p in files)
    if MANIFEST.read_text() != expected:
        raise ValueError('Manifest differs from current files; rebuild first.')
    expected_paths = {ROOT.name + '/' + p.relative_to(ROOT).as_posix(): p for p in files + [MANIFEST]}
    with zipfile.ZipFile(ARCHIVE) as z:
        if z.testzip() is not None or set(z.namelist()) != set(expected_paths):
            raise ValueError('Archive members or ZIP checksum differ.')
        for name,p in expected_paths.items():
            if z.read(name) != p.read_bytes():
                raise ValueError('Archive member differs: ' + name)
    digest = sha(ARCHIVE.read_bytes())
    if ARCHIVE.with_suffix('.zip.sha256').read_text() != f'{digest}  {ARCHIVE.name}\n':
        raise ValueError('Archive digest mismatch.')

if __name__ == '__main__':
    if sys.argv[1:] == ['--check']:
        verify()
        print('Archive members, manifest and SHA256 verified.')
    elif not sys.argv[1:]:
        build()
    else:
        raise SystemExit('usage: python checks/package.py [--check]')
