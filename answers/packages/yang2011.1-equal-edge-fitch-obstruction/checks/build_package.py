#!/usr/bin/env python3
"""Build deterministic self-contained review archive and verify every archived byte."""
from pathlib import Path
import hashlib,json,zipfile
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'submission';OUT.mkdir(exist_ok=True)
IGNORE={'.git','.lake','__pycache__','submission'}
FILES=sorted(p for p in ROOT.rglob('*') if p.is_file()
             and not any(s in IGNORE for s in p.relative_to(ROOT).parts)
             and p.suffix not in {'.aux','.log','.out','.toc','.pyc'})
manifest={'question':'yang2011.1','status':'Partial','verification_record':'docs/verification.md',
          'files':[{'path':str(p.relative_to(ROOT)),'bytes':p.stat().st_size,
                    'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in FILES]}
text=json.dumps(manifest,indent=2)+'\n'
(OUT/'manifest.json').write_text(text)
archive=OUT/'yang2011.1-palomar.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in FILES:
        zi=zipfile.ZipInfo(str(p.relative_to(ROOT)),date_time=(2026,11,29,0,0,0))
        zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o100644<<16
        z.writestr(zi,p.read_bytes())
    zi=zipfile.ZipInfo('MANIFEST.json',date_time=(2026,11,29,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o100644<<16
    z.writestr(zi,text)
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    assert set(z.namelist())=={str(p.relative_to(ROOT)) for p in FILES}|{'MANIFEST.json'}
    for p in FILES:assert z.read(str(p.relative_to(ROOT)))==p.read_bytes()
sha=hashlib.sha256(archive.read_bytes()).hexdigest()
(OUT/'archive.sha256').write_text(sha+'  '+archive.name+'\n')
print(json.dumps({'archive':str(archive),'sha256':sha,'source_files':len(FILES),'bytes':archive.stat().st_size,'bytewise_verification':'passed'},indent=2))
