#!/usr/bin/env python3
"""Build a deterministic standalone source archive and SHA-256 manifest."""
from pathlib import Path
import gzip
import hashlib
import io
import tarfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'submission', '__pycache__', '.lake', '.git'}


def main():
    files = sorted(p for p in ROOT.rglob('*')
                   if p.is_file() and not any(x in EXCLUDED for x in p.relative_to(ROOT).parts)
                   and p.suffix not in {'.aux', '.log', '.out', '.pyc'})
    output = ROOT / 'submission'
    output.mkdir(exist_ok=True)
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode='w', format=tarfile.PAX_FORMAT) as archive:
        for path in files:
            info = archive.gettarinfo(str(path), arcname=f'{ROOT.name}/{path.relative_to(ROOT)}')
            info.uid = info.gid = info.mtime = 0
            info.uname = info.gname = ''
            info.mode = 0o644
            with path.open('rb') as source:
                archive.addfile(info, source)
    target = output / 'source.tar.gz'
    target.write_bytes(gzip.compress(raw.getvalue(), mtime=0))
    lines = [f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}'
             for p in files + [target]]
    (output / 'SHA256SUMS').write_text('\n'.join(lines) + '\n')
    print(f'Packaged {len(files)} files; archive SHA-256: {hashlib.sha256(target.read_bytes()).hexdigest()}')


if __name__ == '__main__':
    main()
