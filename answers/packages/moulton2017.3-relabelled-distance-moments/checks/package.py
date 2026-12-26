#!/usr/bin/env python3
"""Build and replay a deterministic self-contained submission archive."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT=Path(__file__).resolve().parents[1]
EXCLUDED={"submission.zip","SHA256SUMS","SOURCE_MANIFEST.sha256"}
ALLOWED={".lean",".toml",".json",".yaml",".py",".md",".tex",".pdf",""}


def main():
    files=sorted(p for p in ROOT.rglob("*") if p.is_file()
        and p.name not in EXCLUDED and not {"__pycache__",".lake",".git"}&set(p.parts)
        and (p.suffix in ALLOWED or p.name=="lean-toolchain"))
    assert ROOT/"docs/paper.pdf" in files, "Build and review the manuscript PDF first"
    manifest="".join(hashlib.sha256(p.read_bytes()).hexdigest()+"  "+p.relative_to(ROOT).as_posix()+"\n" for p in files)
    (ROOT/"SOURCE_MANIFEST.sha256").write_text(manifest)
    files.append(ROOT/"SOURCE_MANIFEST.sha256")
    target=ROOT/"submission.zip"
    with zipfile.ZipFile(target,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(files):
            info=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),(2026,11,29,0,0,0))
            info.create_system=3
            info.external_attr=0o100644<<16
            info.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(info,p.read_bytes())
    with zipfile.ZipFile(target) as z:
        assert z.testzip() is None
        for p in files:
            assert z.read(p.relative_to(ROOT).as_posix())==p.read_bytes()
    digest=hashlib.sha256(target.read_bytes()).hexdigest()
    (ROOT/"SHA256SUMS").write_text(digest+"  submission.zip\n")
    print(json.dumps({"files":len(files),"archive_bytes":target.stat().st_size,"sha256":digest}))


if __name__=="__main__":
    main()
