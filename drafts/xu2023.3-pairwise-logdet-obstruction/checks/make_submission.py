#!/usr/bin/env python3
"""Deterministic standalone source, original paper, and portable verification evidence.
Build products/dependency caches are excluded; no external submission occurs.
"""
from pathlib import Path
import hashlib,zipfile
ROOT=Path(__file__).resolve().parents[1]
PREFIX='xu2023.3-pairwise-logdet-obstruction/'
SKIP_NAMES={'submission.zip','submission.sha256','MANIFEST.sha256'}
SKIP_PARTS={'.lake','.git','__pycache__','render','rendered','.pytest_cache'}
SKIP_SUFFIXES={'.pyc','.aux','.log','.out','.fls','.fdb_latexmk','.toc','.synctex.gz'}
def main():
 files=[]
 for p in sorted(ROOT.rglob('*')):
  if not p.is_file() or p.name in SKIP_NAMES:continue
  rel=p.relative_to(ROOT)
  if any(x in SKIP_PARTS for x in rel.parts) or p.suffix in SKIP_SUFFIXES:continue
  files.append((rel.as_posix(),p.read_bytes()))
 manifest=''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n' for name,data in files).encode()
 (ROOT/'MANIFEST.sha256').write_bytes(manifest)
 files.append(('MANIFEST.sha256',manifest))
 archive=ROOT/'submission.zip'
 with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for name,data in files:
   info=zipfile.ZipInfo(PREFIX+name,(2026,12,1,0,0,0));info.create_system=3
   info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED
   z.writestr(info,data,compresslevel=9)
 digest=hashlib.sha256(archive.read_bytes()).hexdigest()
 (ROOT/'submission.sha256').write_text(digest+'  submission.zip\n')
 print(f'{len(files)} files; submission.zip SHA-256 {digest}')
if __name__=='__main__':main()
