#!/usr/bin/env python3
"""Create deterministic standalone sources, original paper and portable evidence."""
from pathlib import Path
import hashlib,json,zipfile
ROOT=Path(__file__).resolve().parents[1]
PREFIX='gusfield2004-fine.1-weighted-site-consistency/'
SKIP_NAMES={'submission.zip','submission.sha256','submission.zip.sha256','MANIFEST.sha256','SHA256SUMS','submission.manifest.json'}
SKIP_PARTS={'.lake','.git','__pycache__','render','rendered','.pytest_cache','tmp'}
SKIP_SUFFIXES={'.pyc','.aux','.log','.out','.fls','.fdb_latexmk','.toc','.synctex.gz'}
def main():
 files=[]
 for p in sorted(ROOT.rglob('*')):
  if not p.is_file() or p.name in SKIP_NAMES:continue
  rel=p.relative_to(ROOT)
  if any(x in SKIP_PARTS for x in rel.parts) or p.suffix in SKIP_SUFFIXES:continue
  files.append((rel.as_posix(),p.read_bytes()))
 entries={name:{'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()} for name,data in files}
 jm=(json.dumps(entries,indent=2)+'\n').encode();(ROOT/'submission.manifest.json').write_bytes(jm);files.append(('submission.manifest.json',jm))
 manifest=''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n' for name,data in files).encode()
 for name in ['MANIFEST.sha256','SHA256SUMS']:(ROOT/name).write_bytes(manifest);files.append((name,manifest))
 archive=ROOT/'submission.zip'
 with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for name,data in files:
   info=zipfile.ZipInfo(PREFIX+name,(2026,12,1,0,0,0));info.create_system=3;info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,data,compresslevel=9)
 digest=hashlib.sha256(archive.read_bytes()).hexdigest()
 for name in ['submission.sha256','submission.zip.sha256']:(ROOT/name).write_text(digest+'  submission.zip\n')
 print(f'{len(files)} files; submission.zip SHA-256 {digest}')
if __name__=='__main__':main()
