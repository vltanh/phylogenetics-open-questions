#!/usr/bin/env python3
"""Produce/check a deterministic Palomar submission archive without building Lean."""
from pathlib import Path
import hashlib
import io
import json
import sys
import zipfile

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT/'palomar-submission.zip'
EXCLUDE = {'.DS_Store'}


def artifacts():
    required = ['README.md', 'LICENSE', 'docs/paper.tex', 'docs/paper.pdf',
                'docs/research-log.md', 'checks/verification.json',
                'lean/lakefile.toml', 'lean/lake-manifest.json', 'lean/lean-toolchain',
                'lean/palomar/HistoryPruning/Challenge.lean',
                'lean/palomar/HistoryPruning/Solution.lean',
                'lean/palomar/HistoryPruning/comparator.json',
                'lean/palomar/HistoryPruning/formalization.yaml']
    for name in required:
        assert (ROOT/name).is_file(), f'Missing {name}'
    result = {}
    for p in sorted(ROOT.rglob('*')):
        rel = p.relative_to(ROOT)
        if not p.is_file() or p == OUT or p.name in EXCLUDE:
            continue
        if any(s in {'.lake', '__pycache__', '.git'} for s in rel.parts):
            continue
        if p.suffix in {'.aux', '.log', '.out', '.toc', '.pyc'}:
            continue
        result[rel.as_posix()] = p.read_bytes()
    return result


def archive():
    files = artifacts()
    manifest = ''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n'
                       for name, data in sorted(files.items())).encode()
    files['MANIFEST.sha256'] = manifest
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, data)
    return buffer.getvalue(), len(files)


def main():
    expected, count = archive()
    if '--check' in sys.argv:
        assert OUT.read_bytes() == expected, 'Archive differs; run checks/package.py'
        verb = 'verified'
    else:
        OUT.write_bytes(expected)
        verb = 'created'
    print(json.dumps({'archive': OUT.name, 'status': verb, 'files': count,
                      'sha256': hashlib.sha256(expected).hexdigest(),
                      'bytes': len(expected), 'lean_execution': 'not-run'}, indent=2))

if __name__ == '__main__':
    main()
