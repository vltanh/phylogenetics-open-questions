#!/usr/bin/env python3
"""Build and verify a deterministic self-contained submission archive."""
from pathlib import Path
import hashlib
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_SUFFIXES = {'.aux', '.log', '.out', '.pyc'}


def main():
    subprocess.run([sys.executable, str(ROOT / 'lean/scripts/sync_and_audit.py')], check=True)
    assert (ROOT / 'docs/paper.pdf').is_file()
    files = sorted(p for p in ROOT.rglob('*') if p.is_file()
                   and not {'submission', 'tmp', '__pycache__', '.lake'}.intersection(p.relative_to(ROOT).parts)
                   and p.suffix not in EXCLUDED_SUFFIXES)
    manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest() + '  '
                       + p.relative_to(ROOT).as_posix() + '\n' for p in files)
    out = ROOT / 'submission'
    out.mkdir(exist_ok=True)
    (out / 'CONTENTS.sha256').write_text(manifest)
    target = out / 'palomar-submission.zip'
    with zipfile.ZipFile(target, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files + [out / 'CONTENTS.sha256']:
            name = ROOT.name + '/' + p.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    with zipfile.ZipFile(target) as z:
        assert z.testzip() is None
        for p in files:
            assert z.read(ROOT.name + '/' + p.relative_to(ROOT).as_posix()) == p.read_bytes()
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    (out / 'palomar-submission.zip.sha256').write_text(digest + '  palomar-submission.zip\n')
    print(f'{len(files)} source files archived; SHA256 {digest}')


if __name__ == '__main__':
    main()
