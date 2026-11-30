#!/usr/bin/env python3
"""Reproducible source archive. Does not build Lean or submit to a registry."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import json

root=Path(__file__).resolve().parent.parent
excluded={'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
extensions={'.aux','.log','.out','.fls','.fdb_latexmk','.synctex.gz'}
files=sorted(p for p in root.rglob('*') if p.is_file() and p.name not in excluded
             and p.suffix not in extensions and '__pycache__' not in p.parts
             and '.lake' not in p.parts)
assert (root/'docs/paper.pdf').exists(),'Render and inspect docs/paper.pdf before packaging'
manifest=''.join(sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix()+'\n' for p in files)
(root/'MANIFEST.sha256').write_text(manifest)
files.append(root/'MANIFEST.sha256')
with ZipFile(root/'submission.zip','w',compression=ZIP_DEFLATED,compresslevel=9) as z:
 for p in files:
  name=p.relative_to(root).as_posix()
  info=ZipInfo(name,date_time=(2026,11,29,0,0,0));info.compress_type=ZIP_DEFLATED
  info.external_attr=(0o100644 << 16)
  z.writestr(info,p.read_bytes())
digest=sha256((root/'submission.zip').read_bytes()).hexdigest()
(root/'submission.zip.sha256').write_text(digest+'  submission.zip\n')
with ZipFile(root/'submission.zip') as z:
 for p in files: assert z.read(p.relative_to(root).as_posix())==p.read_bytes()
print(json.dumps({'files':len(files),'archive_sha256':digest,'lean_compiled':False}))
