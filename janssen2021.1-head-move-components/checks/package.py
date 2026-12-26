#!/usr/bin/env python3
"""Deterministically package the complete standalone project and verify bytes."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {'submission.zip', 'submission.sha256', 'MANIFEST.sha256'}
SKIP_SUFFIX = {'.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.pyc'}


def main():
    files = []
    for p in sorted(ROOT.rglob('*')):
        rel = p.relative_to(ROOT)
        if not p.is_file() or any(x in {'.lake', '__pycache__', '.git'} for x in rel.parts):
            continue
        if rel.as_posix() in EXCLUDE or p.suffix in SKIP_SUFFIX:
            continue
        files.append((rel.as_posix(), p.read_bytes()))
    manifest = ''.join(hashlib.sha256(data).hexdigest() + '  ' + name + '\n'
                       for name, data in files).encode()
    (ROOT / 'MANIFEST.sha256').write_bytes(manifest)
    files.append(('MANIFEST.sha256', manifest))
    with zipfile.ZipFile(ROOT / 'submission.zip', 'w', compression=zipfile.ZIP_DEFLATED) as z:
        for name, data in sorted(files):
            zi = zipfile.ZipInfo(name, (2026, 11, 29, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o644 << 16
            z.writestr(zi, data)
    with zipfile.ZipFile(ROOT / 'submission.zip') as z:
        assert z.testzip() is None
        for name, data in files:
            assert z.read(name) == data
    digest = hashlib.sha256((ROOT / 'submission.zip').read_bytes()).hexdigest()
    (ROOT / 'submission.sha256').write_text(digest + '  submission.zip\n')
    print(json.dumps({'files': len(files), 'archive_sha256': digest,
                      'archive_bytes': (ROOT / 'submission.zip').stat().st_size}, indent=2))


if __name__ == '__main__':
    main()
