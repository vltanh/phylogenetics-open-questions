#!/usr/bin/env python3
"""Build or verify deterministic source manifest and Palomar archive."""
from pathlib import Path
import argparse,hashlib,io,zipfile
root=Path(__file__).resolve().parents[1]
skip={'palomar-submission.zip','palomar-submission.zip.sha256','MANIFEST.sha256'}
def sources():
    return sorted(p for p in root.rglob('*') if p.is_file()
                  and p.name not in skip and '__pycache__' not in p.parts
                  and p.suffix not in {'.aux','.log','.out','.toc','.pyc'}
                  and '.lake' not in p.parts)
def sha(data):return hashlib.sha256(data).hexdigest()
manifest=''.join(f'{sha(p.read_bytes())}  {p.relative_to(root).as_posix()}\n' for p in sources())
buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sources():
        name=root.name+'/'+p.relative_to(root).as_posix()
        info=zipfile.ZipInfo(name,(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes())
    info=zipfile.ZipInfo(root.name+'/MANIFEST.sha256',(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
    z.writestr(info,manifest.encode())
archive=buf.getvalue();digest=sha(archive)+'  palomar-submission.zip\n'
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
if args.check:
    assert (root/'MANIFEST.sha256').read_text()==manifest
    assert (root/'palomar-submission.zip').read_bytes()==archive
    assert (root/'palomar-submission.zip.sha256').read_text()==digest
else:
    (root/'MANIFEST.sha256').write_text(manifest)
    (root/'palomar-submission.zip').write_bytes(archive)
    (root/'palomar-submission.zip.sha256').write_text(digest)
print(digest.strip());print(f'{len(sources())} source files; manifest and deterministic archive verified')
