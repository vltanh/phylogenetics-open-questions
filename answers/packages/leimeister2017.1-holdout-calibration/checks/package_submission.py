#!/usr/bin/env python3
"""Create a deterministic Palomar review archive and verify every payload byte."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import hashlib
import io

ROOT=Path(__file__).resolve().parents[1]
IGNORED={'.lake','__pycache__','tmp'}
TEX_TEMP={'.aux','.log','.out','.toc','.fls','.fdb_latexmk'}

def main():
    payload={}
    for path in sorted(ROOT.rglob('*')):
        if not path.is_file():continue
        rel=path.relative_to(ROOT)
        if any(p in IGNORED for p in rel.parts) or path.suffix=='.pyc':continue
        if rel.parts[0]=='submission' and rel.name!='README.md':continue
        if rel.parts[0]=='docs' and path.suffix in TEX_TEMP:continue
        payload[ROOT.name+'/'+rel.as_posix()]=path.read_bytes()
    manifest=''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n' for name,data in payload.items()).encode()
    data=io.BytesIO()
    with ZipFile(data,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
        for name,content in list(payload.items())+[('MANIFEST.sha256',manifest)]:
            info=ZipInfo(name,date_time=(1980,1,1,0,0,0));info.compress_type=ZIP_DEFLATED
            info.external_attr=0o100644<<16;info.create_system=3
            z.writestr(info,content)
    raw=data.getvalue()
    target=ROOT/'submission';target.mkdir(exist_ok=True)
    archive=target/'submission.zip';archive.write_bytes(raw)
    (target/'MANIFEST.sha256').write_bytes(manifest)
    digest=hashlib.sha256(raw).hexdigest()
    (target/'SHA256SUMS').write_text(digest+'  submission.zip\n')
    with ZipFile(io.BytesIO(raw)) as z:
        assert z.testzip() is None
        for name,content in payload.items():assert z.read(name)==content
        assert z.read('MANIFEST.sha256')==manifest
    print({'payload_files':len(payload),'archive_bytes':len(raw),'sha256':digest,'byte_verification':'passed'})

if __name__=='__main__':main()
