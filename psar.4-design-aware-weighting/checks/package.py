#!/usr/bin/env python3
"""Build and byte-verify a deterministic source submission archive."""
from pathlib import Path
import hashlib,json,zipfile
R=Path(__file__).resolve().parents[1]
SKIP={'submission.zip','submission.manifest.json','submission.sha256'}
files=[p for p in R.rglob('*') if p.is_file() and p.name not in SKIP
       and '__pycache__' not in p.parts and p.suffix not in {'.pyc','.aux','.log','.out'}]
files.sort(key=lambda p:p.relative_to(R).as_posix())
manifest={p.relative_to(R).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
(R/'submission.manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
files.append(R/'submission.manifest.json')
with zipfile.ZipFile(R/'submission.zip','w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(files,key=lambda p:p.relative_to(R).as_posix()):
        info=zipfile.ZipInfo(p.relative_to(R).as_posix(),date_time=(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes())
with zipfile.ZipFile(R/'submission.zip') as z:
    for name,sha in manifest.items():
        data=z.read(name)
        assert hashlib.sha256(data).hexdigest()==sha and data==(R/name).read_bytes()
sha=hashlib.sha256((R/'submission.zip').read_bytes()).hexdigest()
(R/'submission.sha256').write_text(sha+'  submission.zip\n')
print(json.dumps({'payload_files':len(manifest),'archive_sha256':sha,'byte_verification':'passed'},indent=2))
