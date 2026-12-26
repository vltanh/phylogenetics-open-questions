#!/usr/bin/env python3
"""Build a deterministic self-contained archive; never submit it externally."""
from pathlib import Path
import hashlib, zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
SUFFIX={'.aux','.log','.out','.toc','.fls','.fdb_latexmk','.pyc'}
files=sorted(f for f in ROOT.rglob('*') if f.is_file() and f.name not in EXCLUDE
             and f.suffix not in SUFFIX and '.lake' not in f.parts and '__pycache__' not in f.parts)
manifest=''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.relative_to(ROOT).as_posix()+'\n' for f in files)
(ROOT/'MANIFEST.sha256').write_text(manifest)
files.append(ROOT/'MANIFEST.sha256');files.sort()
with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for f in files:
        info=zipfile.ZipInfo(ROOT.name+'/'+f.relative_to(ROOT).as_posix(),date_time=(1980,1,1,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,f.read_bytes(),compresslevel=9)
h=hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
(ROOT/'submission.zip.sha256').write_text(h+'  submission.zip\n')
print(f'Packaged {len(files)} files; sha256 {h}')
