#!/usr/bin/env python3
"""Deterministic Palomar draft bundle builder; independent of Lean runtime."""
import hashlib,io,json,stat,sys,zipfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
SUFFIX={'.md','.pdf','.tex','.py','.json','.yaml','.toml','.lean'}

def sha(b):return hashlib.sha256(b).hexdigest()

def payload():
    result={}
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file() or p.is_symlink():continue
        rel=p.relative_to(ROOT)
        if any(x.startswith('.') or x in ('__pycache__','rendered','rendered-2026') for x in rel.parts):continue
        if rel.parts[0] not in ('docs','checks','lean') and rel.as_posix() not in ('README.md','SUBMISSION.md','LICENSE'):continue
        if rel.suffix not in SUFFIX and rel.as_posix() not in ('LICENSE','lean/lean-toolchain'):continue
        result[rel.as_posix()]=p.read_bytes()
    return result

def build():
    items=payload()
    manifest=''.join(f'{sha(items[x])}  {x}\n' for x in sorted(items)).encode()
    items['SHA256SUMS']=manifest
    o=io.BytesIO()
    with zipfile.ZipFile(o,'w',compression=zipfile.ZIP_STORED) as z:
        for rel,data in sorted(items.items()):
            info=zipfile.ZipInfo(f'{ROOT.name}/{rel}',(1980,1,1,0,0,0))
            info.create_system=3;info.external_attr=(stat.S_IFREG|0o644)<<16
            info.compress_type=zipfile.ZIP_STORED
            z.writestr(info,data)
    arch=o.getvalue()
    with zipfile.ZipFile(io.BytesIO(arch)) as z:
        assert z.testzip() is None and len(z.namelist())==len(items)
        assert all(z.read(ROOT.name+'/'+rel)==data for rel,data in items.items())
    return manifest,arch

def main():
    manifest,arch=build()
    zhash=f'{sha(arch)}  submission.zip\n'.encode()
    check='--check' in sys.argv
    for name,content in [('SHA256SUMS',manifest),('submission.zip',arch),('submission.zip.sha256',zhash)]:
        p=ROOT/name
        if check:assert p.read_bytes()==content, name
        else:p.write_bytes(content)
    print(json.dumps({'mode':'checked' if check else 'built','zip_bytes':len(arch),'zip_sha256':sha(arch),'payload_files':len(payload()),'crc':'PASS'}))
if __name__=='__main__':main()
