#!/usr/bin/env python3
"""Deterministic Palomar source bundle and exact file-byte manifest."""
from pathlib import Path
import hashlib
import json
import zipfile
root=Path(__file__).resolve().parents[1]
excluded={'palomar-submission.zip','submission.sha256','manifest.sha256','package_verification.json'}
skip_suffix={'.pyc','.aux','.log','.out','.toc','.fls','.fdb_latexmk'}
files=[]
for p in sorted(root.rglob('*')):
    if not p.is_file() or p.name in excluded or p.suffix in skip_suffix:
        continue
    if any(x in p.parts for x in ['__pycache__','.lake','.lake-workspace','render']):
        continue
    files.append(p)
lines=[hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix() for p in files]
(root/'manifest.sha256').write_text('\n'.join(lines)+'\n')
archive=root/'palomar-submission.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in files+[root/'manifest.sha256']:
        info=zipfile.ZipInfo(root.name+'/'+p.relative_to(root).as_posix(),(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644 << 16
        z.writestr(info,p.read_bytes())
with zipfile.ZipFile(archive) as z:
    for p in files+[root/'manifest.sha256']:
        assert z.read(root.name+'/'+p.relative_to(root).as_posix())==p.read_bytes()
digest=hashlib.sha256(archive.read_bytes()).hexdigest()
(root/'submission.sha256').write_text(digest+'  '+archive.name+'\n')
report={'status':'passed','archive':archive.name,'source_files':len(files),
        'archive_sha256':digest,'archive_matches_sources':True,
        'manifest_verified':True,'palomar_submitted':False,'lean_compiled':False}
(root/'checks/package_verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
