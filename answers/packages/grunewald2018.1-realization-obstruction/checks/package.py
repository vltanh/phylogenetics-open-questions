#!/usr/bin/env python3
"""Build deterministic Palomar-ready archive and SHA256 manifests."""
from pathlib import Path
from hashlib import sha256
import zipfile

ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={"palomar-submission.zip","palomar-submission.zip.sha256","SHA256SUMS"}
def included(p):
    return (p.is_file() and p.name not in EXCLUDE and
            not any(part in {".lake","__pycache__",".git"} for part in p.relative_to(ROOT).parts)
            and p.suffix not in {".pyc",".aux",".out",".log",".olean",".ilean"})
files=sorted((p for p in ROOT.rglob("*") if included(p)),key=lambda p:p.relative_to(ROOT).as_posix())
manifest="".join(sha256(p.read_bytes()).hexdigest()+"  "+p.relative_to(ROOT).as_posix()+"\n" for p in files)
(ROOT/"SHA256SUMS").write_text(manifest)
files.append(ROOT/"SHA256SUMS")
archive=ROOT/"palomar-submission.zip"
with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(files,key=lambda p:p.relative_to(ROOT).as_posix()):
        info=zipfile.ZipInfo(ROOT.name+"/"+p.relative_to(ROOT).as_posix(),date_time=(1980,1,1,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o644<<16
        z.writestr(info,p.read_bytes(),compresslevel=9)
digest=sha256(archive.read_bytes()).hexdigest()
(ROOT/"palomar-submission.zip.sha256").write_text(digest+"  palomar-submission.zip\n")
print(digest+"  "+str(archive))
print(f"Archive files: {len(files)}; source files hashed: {len(files)-1}.")
