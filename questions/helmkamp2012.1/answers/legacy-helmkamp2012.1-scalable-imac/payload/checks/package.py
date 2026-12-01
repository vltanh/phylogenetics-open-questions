#!/usr/bin/env python3
"""Rebuild and check this research package's deterministic submission archive.

Run from any directory. Compilation and external submission are separate steps.
"""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SKIP_NAMES = {'submission.zip', 'submission.sha256', 'MANIFEST.sha256'}
SKIP_PARTS = {'.lake', '__pycache__', '.git'}
SKIP_SUFFIXES = {'.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.synctex.gz', '.pyc'}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def included(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and not any(p in SKIP_PARTS for p in rel.parts)
            and path.name not in SKIP_NAMES
            and not any(path.name.endswith(s) for s in SKIP_SUFFIXES))

def main():
    files = sorted(p for p in ROOT.rglob('*') if included(p))
    assert (ROOT / 'LICENSE').is_file(), 'The package must include its license.'
    assert (ROOT / 'docs/paper.pdf').is_file(), 'Render the paper before packaging.'
    entries = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in files}
    manifest = ''.join(f'{digest(data)}  {name}\n' for name, data in entries.items()).encode()
    (ROOT / 'MANIFEST.sha256').write_bytes(manifest)
    entries['MANIFEST.sha256'] = manifest
    target = ROOT / 'submission.zip'
    with zipfile.ZipFile(target, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(entries.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(target) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == set(entries)
        for name, data in entries.items():
            assert z.read(name) == data, name
    archive_hash = digest(target.read_bytes())
    (ROOT / 'submission.sha256').write_text(f'{archive_hash}  submission.zip\n')
    print(f'{ROOT.name}: {len(entries)} archive members, byte-for-byte match; sha256={archive_hash}')

if __name__ == '__main__':
    main()
