#!/usr/bin/env python3
"""Build an immutable, deterministic source/PDF handoff without compiling Lean."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OMIT = {'MANIFEST.sha256', 'submission.zip', 'submission.zip.sha256'}


def sources():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.name not in OMIT and '.lake' not in p.parts
                  and '__pycache__' not in p.parts
                  and p.suffix not in {'.aux', '.log', '.out', '.toc'})


def main():
    files = sources()
    lines = [hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()
             for p in files]
    manifest = ROOT/'MANIFEST.sha256'
    manifest.write_text('\n'.join(lines)+'\n')
    archive = ROOT/'submission.zip'
    with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files+[manifest]):
            info = zipfile.ZipInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix(), (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compresslevel=9)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT/'submission.zip.sha256').write_text(digest+'  submission.zip\n')
    print(f'{len(files)} source files; ZIP SHA-256 {digest}')


if __name__ == '__main__':
    main()
