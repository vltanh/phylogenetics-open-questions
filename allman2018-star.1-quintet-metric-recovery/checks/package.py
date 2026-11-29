#!/usr/bin/env python3
"""Build a deterministic, self-contained Palomar review archive."""
import hashlib
from pathlib import Path
import zipfile

ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={"submission.zip","submission.zip.sha256","MANIFEST.sha256"}
SKIP_SUFFIX={".aux",".log",".out",".fls",".fdb_latexmk",".pyc"}
files=[]
for path in sorted(ROOT.rglob("*")):
    if not path.is_file():continue
    rel=path.relative_to(ROOT)
    if any(x in {".lake","__pycache__"} for x in rel.parts):continue
    if rel.name in EXCLUDE or path.suffix in SKIP_SUFFIX:continue
    files.append(path)
manifest="".join(hashlib.sha256(p.read_bytes()).hexdigest()+"  "+p.relative_to(ROOT).as_posix()+"\n" for p in files)
(ROOT/"MANIFEST.sha256").write_text(manifest)
with zipfile.ZipFile(ROOT/"submission.zip","w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for path in files+[ROOT/"MANIFEST.sha256"]:
        info=zipfile.ZipInfo(ROOT.name+"/"+path.relative_to(ROOT).as_posix(),(1980,1,1,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o644<<16
        z.writestr(info,path.read_bytes())
digest=hashlib.sha256((ROOT/"submission.zip").read_bytes()).hexdigest()
(ROOT/"submission.zip.sha256").write_text(digest+"  submission.zip\n")
with zipfile.ZipFile(ROOT/"submission.zip") as z:
    for path in files+[ROOT/"MANIFEST.sha256"]:
        assert z.read(ROOT.name+"/"+path.relative_to(ROOT).as_posix())==path.read_bytes()
print(f"Packaged {len(files)+1} files; archive/source bytes agree. SHA256 {digest}")
