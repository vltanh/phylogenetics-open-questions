#!/usr/bin/env python3
"""Build a deterministic, self-contained submission ZIP and verify all entries."""
from pathlib import Path
from hashlib import sha256
import io
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'submission'
OMIT = {'submission/submission.zip', 'submission/SHA256SUMS', 'submission/MANIFEST.sha256'}
OMIT_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.olean', '.ilean', '.trace'}
PREFIX = ROOT.name
STAMP = (2026, 11, 29, 0, 0, 0)


def digest(data):
    return sha256(data).hexdigest()


def payload():
    result = {}
    for path in sorted(ROOT.rglob('*')):
        rel = path.relative_to(ROOT)
        if not path.is_file() or path.is_symlink(): continue
        if '.lake' in rel.parts or '__pycache__' in rel.parts or '.git' in rel.parts: continue
        if rel.as_posix() in OMIT or path.suffix in OMIT_SUFFIXES: continue
        result[rel.as_posix()] = path.read_bytes()
    return result


def archive(files):
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for rel, data in sorted(files.items()):
            info = zipfile.ZipInfo(PREFIX + '/' + rel, date_time=STAMP)
            info.create_system = 3
            info.external_attr = (0o100644 << 16)
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return buffer.getvalue()


def main():
    OUT.mkdir(exist_ok=True)
    files = payload()
    manifest = ''.join(f'{digest(data)}  {rel}\n' for rel, data in sorted(files.items()))
    (OUT / 'MANIFEST.sha256').write_text(manifest)
    files['submission/MANIFEST.sha256'] = manifest.encode()
    first = archive(files)
    second = archive(files)
    assert first == second, 'Archive is not deterministic'
    with zipfile.ZipFile(io.BytesIO(first)) as z:
        assert z.testzip() is None
        assert len(z.infolist()) == len(files)
        for rel, data in files.items():
            assert z.read(PREFIX + '/' + rel) == data
    (OUT / 'submission.zip').write_bytes(first)
    checksum = digest(first)
    (OUT / 'SHA256SUMS').write_text(f'{checksum}  submission.zip\n')
    print(json.dumps({'payload_files': len(files)-1, 'archive_entries': len(files),
                      'bytes': len(first), 'sha256': checksum,
                      'two_builds_identical': True, 'all_entry_checksums_verified': True}, indent=2))


if __name__ == '__main__':
    main()
