#!/usr/bin/env python3
"""Create and verify a deterministic self-contained source submission archive."""
from __future__ import annotations

import hashlib
from pathlib import Path
import zipfile

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"submission.zip"
HASH=ROOT/"submission.sha256"
SKIP_SUFFIXES={".aux",".log",".out",".fls",".fdb_latexmk",".pyc",".dvi",".xdv"}

def main() -> None:
    assert (ROOT/"docs/paper.pdf").is_file(),"Render and inspect the final paper first"
    files=sorted(p for p in ROOT.rglob("*") if p.is_file() and p not in {OUT,HASH}
                 and ".lake" not in p.parts and "__pycache__" not in p.parts
                 and p.suffix not in SKIP_SUFFIXES)
    with zipfile.ZipFile(OUT,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in files:
            info=zipfile.ZipInfo(str(p.relative_to(ROOT)),date_time=(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16
            z.writestr(info,p.read_bytes())
    with zipfile.ZipFile(OUT) as z:
        assert len(z.infolist())==len(files)
        for p in files:
            assert z.read(str(p.relative_to(ROOT)))==p.read_bytes()
    digest=hashlib.sha256(OUT.read_bytes()).hexdigest()
    HASH.write_text(digest+"  submission.zip\n")
    print(f"PASS: {len(files)} files, byte-for-byte archive integrity")
    print("sha256",digest)

if __name__=="__main__":
    main()
