#!/usr/bin/env python3
"""Create or verify a deterministic, standalone Palomar submission archive."""
from pathlib import Path
import hashlib,zipfile,argparse

root=Path(__file__).resolve().parents[1]
ignored={'submission.zip','submission.sha256','MANIFEST.sha256'}
def included(p):
    return p.is_file() and p.name not in ignored and not any(x in p.relative_to(root).parts for x in
       ['.git','.lake','__pycache__','rendered']) and p.suffix not in ['.aux','.log','.out','.fls','.fdb_latexmk']

parser=argparse.ArgumentParser()
parser.add_argument('--check',action='store_true')
args=parser.parse_args()
files=sorted((p for p in root.rglob('*') if included(p)),key=lambda p:str(p.relative_to(root)))
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(root))+'\n' for p in files)
if args.check:
    assert (root/'checks/MANIFEST.sha256').read_text()==manifest
    assert (root/'submission.sha256').read_text()==hashlib.sha256((root/'submission.zip').read_bytes()).hexdigest()+'  submission.zip\n'
    with zipfile.ZipFile(root/'submission.zip') as z:
        assert z.testzip() is None
        expected={str(p.relative_to(root)) for p in files}|{'checks/MANIFEST.sha256'}
        assert set(z.namelist())==expected
        for p in files:assert z.read(str(p.relative_to(root)))==p.read_bytes()
else:
    (root/'checks/MANIFEST.sha256').write_text(manifest)
    with zipfile.ZipFile(root/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in files+[root/'checks/MANIFEST.sha256']:
            info=zipfile.ZipInfo(str(p.relative_to(root)),date_time=(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16
            z.writestr(info,p.read_bytes())
    (root/'submission.sha256').write_text(hashlib.sha256((root/'submission.zip').read_bytes()).hexdigest()+'  submission.zip\n')
print(('Verified' if args.check else 'Created')+f' standalone archive with {len(files)} source/artifact files.')
