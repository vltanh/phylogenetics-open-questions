#!/usr/bin/env python3
"""Build and verify a deterministic source-and-paper submission archive.

No submission is sent, and this command does not run Lean or Comparator.
"""
from pathlib import Path
import gzip
import hashlib
import io
import tarfile


def main():
    root = Path(__file__).resolve().parents[1]
    out = root / 'submission'
    out.mkdir(exist_ok=True)
    ignore_dirs = {'.git', '.lake', '__pycache__', 'submission', 'tmp'}
    ignore_endings = ('.aux', '.log', '.fls', '.fdb_latexmk', '.out', '.toc', '.pyc', '.synctex.gz')
    files = sorted(p for p in root.rglob('*') if p.is_file()
                   and not any(d in ignore_dirs for d in p.relative_to(root).parts)
                   and not p.name.endswith(ignore_endings)
                   and p.name != 'latex-build.txt')
    archive = out / 'palomar-submission.tar.gz'
    with archive.open('wb') as raw, gzip.GzipFile(filename='', fileobj=raw, mode='wb', mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode='w', format=tarfile.PAX_FORMAT) as tar:
            for path in files:
                data = path.read_bytes()
                info = tarfile.TarInfo(str(Path(root.name) / path.relative_to(root)))
                info.size = len(data)
                info.mode = 0o644
                info.mtime = info.uid = info.gid = 0
                info.uname = info.gname = ''
                tar.addfile(info, io.BytesIO(data))
    expected = {str(Path(root.name) / p.relative_to(root)): p.read_bytes() for p in files}
    with tarfile.open(archive, 'r:gz') as tar:
        actual = {m.name: tar.extractfile(m).read() for m in tar.getmembers() if m.isfile()}
    if actual != expected:
        raise RuntimeError('Archive differs from its source files')
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (out / 'SHA256SUMS').write_text(f'{digest}  {archive.name}\n')
    (out / 'README.md').write_text(
        '# Local verification archive\n\n'
        f'`{archive.name}` contains the paper, Lean project, metadata and checks. '
        f'After extraction, use `{root.name}/lean` for Lean and Comparator. '
        'See `docs/SUBMISSION.md` for commands and scope.\n\n'
        'The build compares archived bytes to the sources and records the digest '
        'in `SHA256SUMS`. Rebuild with `python3 checks/package_submission.py`.\n'
    )
    print(f'{root.name}: {len(files)} files, {archive.stat().st_size} bytes, SHA-256 {digest}')


if __name__ == '__main__':
    main()
