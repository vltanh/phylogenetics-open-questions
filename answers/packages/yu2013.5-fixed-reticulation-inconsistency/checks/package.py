#!/usr/bin/env python3
"""Reproducible review/submission archive, without generated build caches."""
from pathlib import Path
import zipfile,json,hashlib,sys,re,subprocess
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'.git','.lake','__pycache__'}
EXT={'.aux','.log','.out','.toc','.pyc'}
def files():
 return sorted(p for p in ROOT.rglob('*') if p.is_file() and not (set(p.parts)&EXCLUDE)
  and p.suffix not in EXT and p.name not in ['submission.zip','MANIFEST.sha256'])
def manifest():
 return ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(ROOT))+'\n' for p in files())
def main():
 subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync.py'),'--check'],check=True)
 for p in (ROOT/'lean').rglob('*.lean'):
  if p.name=='Challenge.lean':continue
  src=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
  src=re.sub(r'--[^\n]*','',src)
  assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src),p
 m=manifest();dest=ROOT/'submission.zip'
 if '--check' in sys.argv:
  assert (ROOT/'MANIFEST.sha256').read_text()==m
  with zipfile.ZipFile(dest) as z:
   expected={str(p.relative_to(ROOT)):p.read_bytes() for p in files()}
   expected['MANIFEST.sha256']=m.encode()
   assert set(z.namelist())==set(expected)
   for name,data in expected.items():assert z.read(name)==data,name
  print('Archive byte equality and admission scan passed')
 else:
  (ROOT/'MANIFEST.sha256').write_text(m)
  with zipfile.ZipFile(dest,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
   for p in files()+[ROOT/'MANIFEST.sha256']:
    info=zipfile.ZipInfo(str(p.relative_to(ROOT)),date_time=(2026,11,29,0,0,0))
    info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
    z.writestr(info,p.read_bytes())
  print('Wrote',dest.name)
if __name__=='__main__':main()
