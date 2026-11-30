#!/usr/bin/env python3
"""Build a deterministic review/submission archive of this question directory."""
from pathlib import Path
import hashlib,json,zipfile
root=Path(__file__).resolve().parents[1]
excluded={'submission.zip','submission-manifest.json','submission.sha256'}
files=[p for p in root.rglob('*') if p.is_file() and p.name not in excluded
       and not any(x in p.parts for x in ['__pycache__','.lake','.git'])
       and p.suffix not in ['.aux','.log','.out','.toc','.fls','.fdb_latexmk']]
files.sort(key=lambda p:p.relative_to(root).as_posix())
manifest={p.relative_to(root).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
(root/'submission-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
files.append(root/'submission-manifest.json')
with zipfile.ZipFile(root/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(files,key=lambda p:p.relative_to(root).as_posix()):
        name=root.name+'/'+p.relative_to(root).as_posix()
        info=zipfile.ZipInfo(name,date_time=(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
sha=hashlib.sha256((root/'submission.zip').read_bytes()).hexdigest()
(root/'submission.sha256').write_text(sha+'  submission.zip\n')
print(f'{len(files)} archive entries; SHA-256 {sha}')
