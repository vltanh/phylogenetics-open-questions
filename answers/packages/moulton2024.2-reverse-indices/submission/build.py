#!/usr/bin/env python3
"""Build or verify the deterministic source archive; standard library only."""
from pathlib import Path
import gzip, hashlib, io, sys, tarfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'submission/source.tar.gz'
EXTERNAL_HASH = ROOT / 'submission/source.tar.gz.sha256'
MANIFEST = ROOT / 'SHA256SUMS'
SKIP_DIRS = {'.git', '.lake', '__pycache__'}
SKIP_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.synctex.gz', '.pyc'}
files = []
for path in sorted(ROOT.rglob('*')):
    rel = path.relative_to(ROOT)
    if not path.is_file() or any(part in SKIP_DIRS for part in rel.parts):
        continue
    if path in (ARCHIVE, EXTERNAL_HASH, MANIFEST) or path.suffix in SKIP_SUFFIXES:
        continue
    files.append((rel.as_posix(), path.read_bytes()))
manifest = ''.join(f'{hashlib.sha256(data).hexdigest()}  {name}\n' for name, data in files).encode()
stream = io.BytesIO()
with gzip.GzipFile(fileobj=stream, mode='wb', filename='', mtime=0) as zipped:
    with tarfile.open(fileobj=zipped, mode='w', format=tarfile.PAX_FORMAT) as archive:
        for name, data in sorted(files + [('SHA256SUMS', manifest)]):
            entry = tarfile.TarInfo(ROOT.name + '/' + name)
            entry.size = len(data)
            entry.mode = 0o644
            entry.mtime = 0
            entry.uid = entry.gid = 0
            entry.uname = entry.gname = ''
            archive.addfile(entry, io.BytesIO(data))
result = stream.getvalue()
checksum = f'{hashlib.sha256(result).hexdigest()}  source.tar.gz\n'.encode()
if '--check' in sys.argv:
    assert MANIFEST.read_bytes() == manifest, 'source manifest is stale'
    assert ARCHIVE.read_bytes() == result, 'archive differs from reproducible source snapshot'
    assert EXTERNAL_HASH.read_bytes() == checksum, 'archive checksum is stale'
else:
    MANIFEST.write_bytes(manifest)
    ARCHIVE.write_bytes(result)
    EXTERNAL_HASH.write_bytes(checksum)
print(f'{len(files)} source artifacts; archive reproducibility and SHA-256 manifest: PASS')
