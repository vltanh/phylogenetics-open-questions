#!/usr/bin/env python3
import hashlib,pathlib,zipfile
ROOT=pathlib.Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
def payload():
    return sorted(p for p in ROOT.rglob('*') if p.is_file() and not any(part in {'.lake','__pycache__','.git'} for part in p.relative_to(ROOT).parts)
        and p.name not in EXCLUDE and p.suffix not in {'.aux','.log','.out','.pyc'} )
files=payload()
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files)
(ROOT/'MANIFEST.sha256').write_text(manifest)
files.append(ROOT/'MANIFEST.sha256');files.sort()
with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in files:
        i=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),(2026,11,29,0,0,0));i.external_attr=0o100644<<16;i.compress_type=zipfile.ZIP_DEFLATED
        z.writestr(i,p.read_bytes())
h=hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
(ROOT/'submission.zip.sha256').write_text(h+'  submission.zip\n')
with zipfile.ZipFile(ROOT/'submission.zip') as z:
    for p in files:assert z.read(p.relative_to(ROOT).as_posix())==p.read_bytes()
print(f'{len(files)} archive entries; sha256 {h}')
