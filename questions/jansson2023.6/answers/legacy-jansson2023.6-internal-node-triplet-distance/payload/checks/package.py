#!/usr/bin/env python3
"""Build/check a deterministic submission ZIP and SHA-256 manifest."""
from pathlib import Path
import argparse
import hashlib
import io
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE_NAMES = {'submission.zip', 'submission.zip.sha256', 'MANIFEST.sha256'}
EXCLUDE_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.toc'}


def build(check=False):
    subprocess.run([sys.executable, str(ROOT/'lean/scripts/source_audit.py')], check=True)
    paths = sorted(p for p in ROOT.rglob('*') if p.is_file()
                   and p.name not in EXCLUDE_NAMES
                   and p.suffix not in EXCLUDE_SUFFIXES
                   and not {'__pycache__', '.lake'}.intersection(p.parts))
    manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+
                       p.relative_to(ROOT).as_posix()+'\n' for p in paths)
    mf = ROOT/'MANIFEST.sha256'
    if check:
        assert mf.read_text() == manifest, 'Manifest differs'
    else:
        mf.write_text(manifest)
    paths.append(mf)
    out = io.BytesIO()
    with zipfile.ZipFile(out, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(paths):
            entry = zipfile.ZipInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix(), (2026,11,29,0,0,0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o644 << 16
            z.writestr(entry, p.read_bytes())
    archive = ROOT/'submission.zip'
    if check:
        assert archive.read_bytes() == out.getvalue(), 'Archive is not reproducible'
    else:
        archive.write_bytes(out.getvalue())
    digest = hashlib.sha256(out.getvalue()).hexdigest()+'  submission.zip\n'
    checksum = ROOT/'submission.zip.sha256'
    if check:
        assert checksum.read_text() == digest
    else:
        checksum.write_text(digest)
    # Read back each member rather than merely trusting the builder.
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for p in paths:
            assert z.read(ROOT.name+'/'+p.relative_to(ROOT).as_posix()) == p.read_bytes()
    print(f'Archive members: {len(paths)}; byte-reproducibility/hash checks PASS')
    print(digest.strip())


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--check', action='store_true')
    build(p.parse_args().check)
