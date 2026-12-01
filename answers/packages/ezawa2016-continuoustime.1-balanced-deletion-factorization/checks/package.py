#!/usr/bin/env python3
"""Build or verify the deterministic, self-contained submission archive."""
from pathlib import Path
import hashlib
import io
import json
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {'submission.zip', 'submission-manifest.json', 'submission.sha256'}
EXCLUDED_PARTS = {'.lake', '__pycache__', 'tmp'}
EXCLUDED_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.pyc'}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def build():
    files = [p for p in ROOT.rglob('*') if p.is_file()
             and p.name not in GENERATED
             and not EXCLUDED_PARTS.intersection(p.relative_to(ROOT).parts)
             and p.suffix not in EXCLUDED_SUFFIXES]
    files.sort(key=lambda p: p.relative_to(ROOT).as_posix())
    manifest = {'question_id': 'ezawa2016-continuoustime.1',
                'status': 'Partial; source-reviewed uncompiled Lean draft',
                'project_root': 'lean', 'files': []}
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in files:
            relative, content = path.relative_to(ROOT).as_posix(), path.read_bytes()
            info = zipfile.ZipInfo(relative, date_time=(2026, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, content, compresslevel=9)
            manifest['files'].append({'path': relative, 'size': len(content), 'sha256': sha256(content)})
    content = buffer.getvalue()
    manifest['archive_sha256'] = sha256(content)
    return content, json.dumps(manifest, indent=2)+'\n'


def main():
    content, manifest_text = build()
    expected = {'submission.zip': content,
                'submission-manifest.json': manifest_text.encode(),
                'submission.sha256': (sha256(content)+'  submission.zip\n').encode()}
    for name, data in expected.items():
        path = ROOT/name
        if '--check' in sys.argv:
            assert path.read_bytes() == data, f'Stale archive or manifest: {name}'
        else:
            path.write_bytes(data)
    with zipfile.ZipFile(io.BytesIO(content)) as archive:
        assert archive.testzip() is None
        for item in json.loads(manifest_text)['files']:
            assert archive.read(item['path']) == (ROOT/item['path']).read_bytes()
    print(json.dumps({'status': 'verified' if '--check' in sys.argv else 'built and verified',
                      'files': len(json.loads(manifest_text)['files']), 'bytes': len(content),
                      'sha256': sha256(content)}, indent=2))


if __name__ == '__main__':
    main()
