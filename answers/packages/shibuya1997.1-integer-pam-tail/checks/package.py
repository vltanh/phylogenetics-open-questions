#!/usr/bin/env python3
"""Build a deterministic complete submission archive and verify its content manifest."""
from pathlib import Path
import hashlib, json, zipfile, sys, io
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission.sha256','submission-manifest.json'}
BAD_SUFFIX={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}
def eligible(p):
    rel=p.relative_to(ROOT)
    return (p.is_file() and rel.as_posix() not in EXCLUDE
            and not any(s in {'.lake','__pycache__','.tmp'} for s in rel.parts)
            and p.suffix not in BAD_SUFFIX)
files=sorted(p for p in ROOT.rglob('*') if eligible(p))
manifest={p.relative_to(ROOT).as_posix():{'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
            'bytes':p.stat().st_size} for p in files}
mb=(json.dumps({'format':1,'root':ROOT.name,'files':manifest},indent=2,sort_keys=True)+'\n').encode()
buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in files:
        info=zipfile.ZipInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix(),(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes())
    info=zipfile.ZipInfo(ROOT.name+'/submission-manifest.json',(2026,11,29,0,0,0))
    info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
    z.writestr(info,mb)
data=buf.getvalue();sha=hashlib.sha256(data).hexdigest()
if '--check' in sys.argv:
    assert (ROOT/'submission.zip').read_bytes()==data,'Archive is stale'
    assert (ROOT/'submission-manifest.json').read_bytes()==mb,'Manifest is stale'
    assert (ROOT/'submission.sha256').read_text()==sha+'  submission.zip\n'
else:
    (ROOT/'submission.zip').write_bytes(data)
    (ROOT/'submission-manifest.json').write_bytes(mb)
    (ROOT/'submission.sha256').write_text(sha+'  submission.zip\n')
with zipfile.ZipFile(io.BytesIO(data)) as z:
    for name,entry in manifest.items():
        content=z.read(ROOT.name+'/'+name)
        assert hashlib.sha256(content).hexdigest()==entry['sha256'] and len(content)==entry['bytes']
print(json.dumps({'members':len(manifest)+1,'sha256':sha,'bytes':len(data),'mode':'check' if '--check' in sys.argv else 'build'}))
