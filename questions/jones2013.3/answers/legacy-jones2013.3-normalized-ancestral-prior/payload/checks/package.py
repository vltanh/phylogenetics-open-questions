#!/usr/bin/env python3
"""Build a deterministic submission archive of this question directory."""
from pathlib import Path
import gzip
import hashlib
import io
import tarfile

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / 'submission'


def included(path):
    relative = path.relative_to(ROOT)
    return (path.is_file() and 'submission' not in relative.parts
            and '__pycache__' not in relative.parts and '.lake' not in relative.parts
            and path.suffix not in {'.aux', '.out', '.log', '.pyc'})


def main():
    OUTPUT.mkdir(exist_ok=True)
    files = sorted(p for p in ROOT.rglob('*') if included(p))
    manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest() + '  ' +
                       p.relative_to(ROOT).as_posix() + '\n' for p in files)
    (OUTPUT / 'MANIFEST.sha256').write_text(manifest)
    archive = OUTPUT / 'jones2013.3-normalized-ancestral-prior.tar.gz'
    with archive.open('wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode='w') as tar:
                for path in files:
                    info = tar.gettarinfo(str(path), arcname=f'{ROOT.name}/{path.relative_to(ROOT)}')
                    info.uid = info.gid = info.mtime = 0
                    info.uname = info.gname = ''
                    info.mode = 0o644
                    with path.open('rb') as payload:
                        tar.addfile(info, payload)
                payload = manifest.encode()
                info = tarfile.TarInfo(f'{ROOT.name}/submission/MANIFEST.sha256')
                info.size = len(payload)
                info.mode = 0o644
                tar.addfile(info, io.BytesIO(payload))
    checksum = hashlib.sha256(archive.read_bytes()).hexdigest()
    (OUTPUT / 'SHA256SUMS').write_text(checksum + '  ' + archive.name + '\n')
    with tarfile.open(archive, 'r:gz') as tar:
        assert len(tar.getmembers()) == len(files) + 1
        for path in files:
            member = f'{ROOT.name}/{path.relative_to(ROOT)}'
            assert tar.extractfile(member).read() == path.read_bytes()
    print(f'{archive.name}: {len(files)} payload files; SHA-256 {checksum}')


if __name__ == '__main__':
    main()
