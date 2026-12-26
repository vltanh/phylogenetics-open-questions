#!/usr/bin/env python3
"""Create a reproducible review/submission archive after paper generation."""
from pathlib import Path
import hashlib
import json
import zipfile

root=Path(__file__).resolve().parents[1]
assert (root/'docs/paper.pdf').is_file(),'Build docs/paper.pdf first.'
ignored={'submission.zip','submission.sha256','PACKAGE_MANIFEST.json'}
files=sorted(p for p in root.rglob('*') if p.is_file() and p.name not in ignored
             and '.lake' not in p.parts and '__pycache__' not in p.parts
             and p.suffix not in {'.aux','.log','.out','.fls','.fdb_latexmk','.dvi','.xdv'})
manifest={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
(root/'PACKAGE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
files.append(root/'PACKAGE_MANIFEST.json')
with zipfile.ZipFile(root/'submission.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for p in sorted(files):
        info=zipfile.ZipInfo(str(p.relative_to(root)),date_time=(1980,1,1,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o644<<16
        z.writestr(info,p.read_bytes())
digest=hashlib.sha256((root/'submission.zip').read_bytes()).hexdigest()
(root/'submission.sha256').write_text(f'{digest}  submission.zip\n')
print(f'{len(files)} archived files; SHA-256 {digest}')
