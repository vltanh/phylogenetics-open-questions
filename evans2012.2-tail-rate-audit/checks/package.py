#!/usr/bin/env python3
"""Create a deterministic, self-contained submission archive; never submit it."""
from pathlib import Path
import hashlib
import zipfile

root = Path(__file__).resolve().parents[1]
excluded_suffixes = {'.aux', '.log', '.out', '.toc', '.pyc'}
paths = sorted(p for p in root.rglob('*') if p.is_file()
               and p.name not in {'palomar-package.zip', 'SHA256SUMS'}
               and p.suffix not in excluded_suffixes
               and not any(part in {'.lake', '__pycache__', '.git'} for part in p.parts))
manifest = '\n'.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(root))
                     for p in paths)+'\n'
(root/'SHA256SUMS').write_text(manifest)
paths.append(root/'SHA256SUMS')
with zipfile.ZipFile(root/'palomar-package.zip', 'w', zipfile.ZIP_DEFLATED) as z:
    for p in sorted(paths):
        info = zipfile.ZipInfo(root.name+'/'+str(p.relative_to(root)), (2026,11,29,0,0,0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        z.writestr(info, p.read_bytes())
print(f'Packaged {len(paths)} files; no external submission was made.')
