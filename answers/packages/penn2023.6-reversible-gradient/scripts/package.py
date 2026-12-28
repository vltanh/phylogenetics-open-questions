#!/usr/bin/env python3
"""Build and immediately verify a deterministic Palomar ZIP; no remote submission."""
from pathlib import Path
import hashlib, json, zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','SHA256SUMS'}
def files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.name not in EXCLUDE
                  and not any(x in {'.lake','__pycache__','.git'} for x in p.parts)
                  and p.suffix not in {'.pyc','.aux','.log','.out','.olean','.ilean'})
entries=files()
assert (ROOT/'docs/paper.pdf').is_file(), 'Render the paper first'
assert (ROOT/'checks/static_receipt.json').is_file(), 'Run static checks first'
lines=[hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix() for p in entries]
(ROOT/'SHA256SUMS').write_text('\n'.join(lines)+'\n')
entries.append(ROOT/'SHA256SUMS')
archive=ROOT/'submission.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(entries):
        info=zipfile.ZipInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix(),(1980,1,1,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes())
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    for line in lines:
        digest,name=line.split('  ',1)
        assert hashlib.sha256(z.read(ROOT.name+'/'+name)).hexdigest()==digest
print(json.dumps({'archive':archive.name,'payload_files':len(entries),
                  'archive_bytes':archive.stat().st_size,
                  'archive_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),
                  'all_payload_hashes_verified':True,'remote_submission':False},sort_keys=True))
