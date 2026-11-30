#!/usr/bin/env python3
"""Build a deterministic review/submission source bundle and SHA-256 manifest."""
from pathlib import Path
import hashlib
import json
import zipfile
ROOT=Path(__file__).resolve().parent.parent
OUT=ROOT/'submission'
FIXED_TIME=(2026,11,29,0,0,0)
SKIP_SUFFIXES={'.aux','.log','.out','.toc','.pyc','.olean','.ilean'}

def sha(data):return hashlib.sha256(data).hexdigest()

def build():
    OUT.mkdir(exist_ok=True)
    paths=sorted(p for p in ROOT.rglob('*') if p.is_file()
        and 'submission' not in p.relative_to(ROOT).parts
        and '.lake' not in p.relative_to(ROOT).parts
        and '__pycache__' not in p.relative_to(ROOT).parts
        and p.suffix not in SKIP_SUFFIXES)
    payload={p.relative_to(ROOT).as_posix():p.read_bytes() for p in paths}
    manifest=''.join(f'{sha(data)}  {name}\n' for name,data in payload.items()).encode()
    (OUT/'SHA256SUMS').write_bytes(manifest)
    archive=OUT/'palomar-eulenstein1998.2-rf-envelopes.zip'
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in sorted({**payload,'submission/SHA256SUMS':manifest}.items()):
            info=zipfile.ZipInfo(ROOT.name+'/'+name,FIXED_TIME)
            info.compress_type=zipfile.ZIP_DEFLATED
            info.create_system=3
            info.external_attr=(0o100644<<16)
            z.writestr(info,data)
    digest=sha(archive.read_bytes())
    (OUT/'archive.sha256').write_text(digest+'  '+archive.name+'\n')
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for name,data in payload.items():
            assert z.read(ROOT.name+'/'+name)==data
    report={'archive':archive.name,'sha256':digest,'payload_files':len(payload),
            'zip_entries':len(payload)+1,'zip_bytes':archive.stat().st_size,
            'fixed_zip_timestamp':'2026-11-29T00:00:00','status':'PASS'}
    (OUT/'bundle-report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps(report,sort_keys=True))
    return digest

if __name__=='__main__':
    first=build()
    second=build()
    assert first==second,'Archive is not reproducible'
    print('PASS: repeated archive build is byte-identical')
