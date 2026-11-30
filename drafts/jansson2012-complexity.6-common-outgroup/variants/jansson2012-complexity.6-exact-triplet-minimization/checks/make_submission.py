#!/usr/bin/env python3
"""Create a deterministic standalone archive and source fingerprints."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SKIP_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.toc'}
files = sorted(p for p in ROOT.rglob('*') if p.is_file()
               and p.name not in {'submission.zip', 'MANIFEST.sha256'}
               and p.suffix not in SKIP_SUFFIXES
               and not any(x in {'__pycache__', '.lake', 'render'} for x in p.relative_to(ROOT).parts))
manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest() + '  ' + p.relative_to(ROOT).as_posix() + '\n'
                   for p in files)
(ROOT / 'MANIFEST.sha256').write_text(manifest)
files.append(ROOT / 'MANIFEST.sha256')
with zipfile.ZipFile(ROOT / 'submission.zip', 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as out:
    for path in sorted(files):
        entry = zipfile.ZipInfo(path.relative_to(ROOT).as_posix(), (2026, 11, 29, 0, 0, 0))
        entry.compress_type = zipfile.ZIP_DEFLATED
        entry.external_attr = 0o644 << 16
        out.writestr(entry, path.read_bytes())
print(f'Packaged {len(files)} files.')
