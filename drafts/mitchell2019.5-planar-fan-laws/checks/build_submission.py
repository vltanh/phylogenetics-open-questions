#!/usr/bin/env python3
"""Build a deterministic source dossier; no external submission is performed."""
from pathlib import Path
import hashlib,zipfile,json
root=Path(__file__).resolve().parents[1]
exclude={'submission.zip','submission.zip.sha256','manifest.sha256'}
skip_suffix={'.aux','.log','.out','.toc','.fls','.fdb_latexmk','.synctex.gz','.pyc'}
files=sorted(p for p in root.rglob('*') if p.is_file()
 and p.name not in exclude and not any(a in {'.lake','__pycache__','.git'} for a in p.parts)
 and p.suffix not in skip_suffix)
assert (root/'docs/paper.pdf').exists(),'Render and inspect paper.pdf before packaging'
lines=[hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(root)) for p in files]
(root/'manifest.sha256').write_text('\n'.join(lines)+'\n')
with zipfile.ZipFile(root/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for p in files+[root/'manifest.sha256']:
  info=zipfile.ZipInfo(str(p.relative_to(root)),date_time=(2026,11,29,0,0,0))
  info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=(0o100644<<16)
  z.writestr(info,p.read_bytes())
archive=hashlib.sha256((root/'submission.zip').read_bytes()).hexdigest()
(root/'submission.zip.sha256').write_text(archive+'  submission.zip\n')
with zipfile.ZipFile(root/'submission.zip') as z:
 assert z.testzip() is None
 for p in files:
  assert z.read(str(p.relative_to(root)))==p.read_bytes()
print(json.dumps({'payload_files':len(files),'archive_sha256':archive,'archive_bytes':(root/'submission.zip').stat().st_size,
                  'byte_agreement':True,'external_submission':False},indent=2))
