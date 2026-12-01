#!/usr/bin/env python3
"""Build a deterministic source+paper ZIP with per-member checksum manifest."""
from pathlib import Path
import hashlib, json, zipfile, io
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission-manifest.json','submission.zip.sha256'}
items=[]
for path in ROOT.rglob('*'):
    if path.is_file():
        rel=path.relative_to(ROOT)
        if any(x in ('_render','__pycache__','.lake') for x in rel.parts) or path.name in EXCLUDE or path.suffix in {'.pyc','.log','.aux','.out'}: continue
        items.append((rel.as_posix(),path.read_bytes()))
items.sort()
bio=io.BytesIO()
with zipfile.ZipFile(bio,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name,data in items:
        info=zipfile.ZipInfo(name,(1980,1,1,0,0,0)); info.compress_type=zipfile.ZIP_DEFLATED; info.external_attr=0o100644 << 16
        z.writestr(info,data)
result=bio.getvalue()
(ROOT/'submission.zip').write_bytes(result)
sha=hashlib.sha256(result).hexdigest()
(ROOT/'submission.zip.sha256').write_text(sha+'  submission.zip\n')
manifest={'question':'gascuel2010.2','status':'Partial','lean':'10 kernel-checked finite and algebraic targets','zip_sha256':sha,'files':[{'name':n,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()} for n,b in items]}
(ROOT/'submission-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(ROOT/'submission.zip') as z:
    assert z.namelist()==[name for name,data in items]
    for name,data in items: assert z.read(name)==data
print(json.dumps({'files':len(items),'bytes':len(result),'sha256':sha}))
