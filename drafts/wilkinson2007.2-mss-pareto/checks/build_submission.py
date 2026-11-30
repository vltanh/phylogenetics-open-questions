#!/usr/bin/env python3
"""Create deterministic submission archive and payload SHA-256 manifest."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.pyc'}


def payload():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and not any(x in p.relative_to(ROOT).parts for x in
                              ('submission', '.lake', '__pycache__'))
                  and p.suffix not in EXCLUDED_SUFFIXES)


def main():
    destination = ROOT/'submission'
    destination.mkdir(exist_ok=True)
    files = payload()
    manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+
                       p.relative_to(ROOT).as_posix()+'\n' for p in files)
    (destination/'SHA256SUMS').write_text(manifest)
    archive = destination/'palomar-submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in files+[destination/'SHA256SUMS']:
            name = ROOT.name+'/'+path.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo(name, date_time=(2026,11,29,0,0,0))
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    print(f'{len(files)} payload files; {archive.stat().st_size} archive bytes')
    print('Archive SHA-256: '+hashlib.sha256(archive.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
