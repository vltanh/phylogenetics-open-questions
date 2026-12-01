#!/usr/bin/env python3
"""Build and independently check a deterministic research submission archive.

Run from any directory: python checks/build_bundle.py
The archive records reviewed sources, not a Lean build or a submission receipt.
"""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SKIP_DIRS = {'.git', '.lake', '__pycache__', 'rendered', 'tmp'}
SKIP_NAMES = {'submission.zip', 'submission.sha256', 'MANIFEST.json'}
SKIP_SUFFIXES = {'.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.synctex.gz', '.toc', '.pyc'}

def included(p):
    rel = p.relative_to(ROOT)
    return (p.is_file() and not any(x in SKIP_DIRS for x in rel.parts)
            and p.name not in SKIP_NAMES and p.suffix not in SKIP_SUFFIXES)

def main():
    files = sorted((p for p in ROOT.rglob('*') if included(p)),
                   key=lambda p: p.relative_to(ROOT).as_posix())
    records = [dict(path=p.relative_to(ROOT).as_posix(), size=p.stat().st_size,
                    sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in files]
    manifest = {'format': 1, 'question_directory': ROOT.name,
                'verification': 'Source-reviewed Lean draft; uncompiled. No external submission.',
                'files': records}
    mpath = ROOT / 'MANIFEST.json'
    mpath.write_text(json.dumps(manifest, indent=2) + '\n')
    archive = ROOT / 'submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files + [mpath]:
            info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert sorted(z.namelist()) == sorted([r['path'] for r in records] + ['MANIFEST.json'])
        for r in records:
            data = z.read(r['path'])
            assert len(data) == r['size']
            assert hashlib.sha256(data).hexdigest() == r['sha256']
            assert data == (ROOT / r['path']).read_bytes()
        assert json.loads(z.read('MANIFEST.json')) == manifest
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / 'submission.sha256').write_text(digest + '  submission.zip\n')
    print(json.dumps({'files': len(records), 'entries': len(records) + 1,
                      'archive_bytes': archive.stat().st_size, 'sha256': digest}))

if __name__ == '__main__':
    main()
