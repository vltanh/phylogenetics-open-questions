#!/usr/bin/env python3
"""Build a deterministic complete source archive and SHA-256 file manifest."""
from pathlib import Path
import hashlib
import zipfile

ROOT=Path(__file__).resolve().parents[1]
EXCLUDED={'submission.zip','MANIFEST.sha256'}
EXCLUDED_PARTS={'.lake','__pycache__','rendered','.git'}
EXCLUDED_SUFFIXES={'.aux','.log','.out','.toc','.synctex','.pyc'}
files=[]
for p in sorted(ROOT.rglob('*')):
    rel=p.relative_to(ROOT)
    if not p.is_file() or str(rel) in EXCLUDED or any(v in EXCLUDED_PARTS for v in rel.parts):continue
    if p.suffix in EXCLUDED_SUFFIXES or p.name.endswith('.synctex.gz'):continue
    files.append(p)
manifest=ROOT/'MANIFEST.sha256'
manifest.write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files))
files.append(manifest)
with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(files):
        info=zipfile.ZipInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix(),date_time=(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644 << 16
        z.writestr(info,p.read_bytes())
print(f'Packaged {len(files)} files ({(ROOT/"submission.zip").stat().st_size} bytes); no Lean compilation.')
