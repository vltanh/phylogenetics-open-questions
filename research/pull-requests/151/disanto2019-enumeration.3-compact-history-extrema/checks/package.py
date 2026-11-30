#!/usr/bin/env python3
"""Build a deterministic source archive and verify every archived byte."""
from pathlib import Path
import hashlib,json,zipfile
root=Path(__file__).resolve().parents[1]
exclude={'submission.zip','submission-manifest.json'}
items=[]
for p in sorted(root.rglob('*')):
    if not p.is_file() or p.name in exclude:
        continue
    rel=p.relative_to(root)
    if any(x in {'.lake','__pycache__'} for x in rel.parts):
        continue
    if p.suffix in {'.aux','.log','.out','.toc','.pyc','.olean','.ilean'}:
        continue
    items.append((p,root.name+'/'+str(rel)))
manifest={'question':'disanto2019-enumeration.3','project_path':root.name+'/lean',
          'status':'source-reviewed uncompiled draft; not submitted to Palomar',
          'files':[{'path':name,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
                    'bytes':p.stat().st_size}for p,name in items]}
manifest_bytes=(json.dumps(manifest,indent=2)+'\n').encode()
(root/'submission-manifest.json').write_bytes(manifest_bytes)
with zipfile.ZipFile(root/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p,name in items:
        info=zipfile.ZipInfo(name,(2026,11,29,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes())
    info=zipfile.ZipInfo(root.name+'/submission-manifest.json',(2026,11,29,0,0,0))
    info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
    z.writestr(info,manifest_bytes)
with zipfile.ZipFile(root/'submission.zip') as z:
    assert len(z.namelist())==len(items)+1
    for p,name in items:
        assert z.read(name)==p.read_bytes(),name
    assert z.read(root.name+'/submission-manifest.json')==manifest_bytes
print(f'Archive verified: {len(items)} source files plus manifest; {len(items)+1} entries.')
print('SHA256',hashlib.sha256((root/'submission.zip').read_bytes()).hexdigest())
