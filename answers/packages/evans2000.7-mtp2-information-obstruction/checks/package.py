#!/usr/bin/env python3
"""Build a deterministic manuscript and source package."""
from pathlib import Path
import gzip, hashlib, io, json, tarfile
ROOT=Path(__file__).resolve().parents[1]
target=ROOT/'palomar-submission.tar.gz'
excluded={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}
paths=sorted(p for p in ROOT.rglob('*') if p.is_file()
    and p.name not in {'palomar-submission.tar.gz','palomar-submission.sha256','palomar-submission.tar.gz.sha256','package-contents.json'}
    and not any(x in {'.lake','__pycache__','submission','.git'} for x in p.relative_to(ROOT).parts)
    and p.suffix not in excluded and not p.name.startswith('build-pass'))
buffer=io.BytesIO(); contents=[]
with tarfile.open(fileobj=buffer,mode='w',format=tarfile.PAX_FORMAT) as archive:
    for path in paths:
        data=path.read_bytes(); relative=path.relative_to(ROOT).as_posix()
        member=tarfile.TarInfo(ROOT.name+'/'+relative)
        member.size=len(data); member.mode=0o644; member.mtime=0
        archive.addfile(member,io.BytesIO(data))
        contents.append({'path':relative,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()})
with target.open('wb') as stream:
    with gzip.GzipFile(fileobj=stream,mode='wb',mtime=0,filename='') as compressed:
        compressed.write(buffer.getvalue())
digest=hashlib.sha256(target.read_bytes()).hexdigest()
(ROOT/'palomar-submission.sha256').write_text(digest+'  '+target.name+'\n')
(ROOT/(target.name+'.sha256')).write_text(digest+'  '+target.name+'\n')
(ROOT/'package-contents.json').write_text(json.dumps({'archive':target.name,'sha256':digest,
    'files':contents},indent=2)+'\n')
with tarfile.open(target,'r:gz') as archive:
    assert len(archive.getmembers())==len(contents)
    for item in contents:
        assert hashlib.sha256(archive.extractfile(ROOT.name+'/'+item['path']).read()).hexdigest()==item['sha256']
print(json.dumps({'result':'PASS','archive':target.name,'files':len(contents),'sha256':digest,
    'all_archived_contents_verified':True},indent=2))
