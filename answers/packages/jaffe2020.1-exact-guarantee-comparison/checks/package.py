#!/usr/bin/env python3
"""Create a deterministic preparation archive and verify every archived byte."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_NAMES = {'submission.zip', 'submission.sha256', 'MANIFEST.sha256'}
EXCLUDED_SUFFIXES = {'.aux', '.fdb_latexmk', '.fls', '.log', '.out', '.pyc'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    files = sorted(p for p in ROOT.rglob('*') if p.is_file()
        and p.name not in EXCLUDED_NAMES and p.suffix not in EXCLUDED_SUFFIXES
        and not {'.lake', '__pycache__'}.intersection(p.relative_to(ROOT).parts))
    manifest = ''.join(f'{digest(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n' for p in files)
    manifest_path = ROOT / 'MANIFEST.sha256'
    manifest_path.write_text(manifest)
    files = sorted(files + [manifest_path])
    archive = ROOT / 'submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in files:
            name = ROOT.name + '/' + path.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, path.read_bytes(), compresslevel=9)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for path in files:
            name = ROOT.name + '/' + path.relative_to(ROOT).as_posix()
            assert z.read(name) == path.read_bytes(), name
    (ROOT / 'submission.sha256').write_text(f'{digest(archive.read_bytes())}  submission.zip\n')
    print(f'{len(files)} archive members; all archived bytes verified; {archive.stat().st_size} bytes.')


if __name__ == '__main__':
    main()
