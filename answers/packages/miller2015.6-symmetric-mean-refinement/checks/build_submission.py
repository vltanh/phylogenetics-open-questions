#!/usr/bin/env python3
"""Build a deterministic standalone Palomar-review archive, without submission."""
from pathlib import Path
import hashlib,zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'palomar-submission.zip','manifest.sha256','__pycache__','.lake','missfont.log','texput.log'}
SUFFIXES={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}
files=sorted(p for p in ROOT.rglob('*') if p.is_file()
             and not any(part in EXCLUDE for part in p.relative_to(ROOT).parts)
             and p.suffix not in SUFFIXES)
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files)
(ROOT/'manifest.sha256').write_text(manifest)
archive=ROOT/'palomar-submission.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for name,data in [(p.relative_to(ROOT).as_posix(),p.read_bytes()) for p in files]+[('manifest.sha256',manifest.encode())]:
  info=zipfile.ZipInfo(name,date_time=(2026,11,29,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
  info.external_attr=0o100644<<16;z.writestr(info,data,compresslevel=9)
with zipfile.ZipFile(archive) as z:
 assert z.testzip() is None
 for line in z.read('manifest.sha256').decode().splitlines():
  digest,name=line.split('  ',1)
  assert hashlib.sha256(z.read(name)).hexdigest()==digest
  assert z.read(name)==(ROOT/name).read_bytes()
print(f'{len(files)} files; hashes and archive/source identity verified.')
print(f'Archive SHA-256: {hashlib.sha256(archive.read_bytes()).hexdigest()}')
