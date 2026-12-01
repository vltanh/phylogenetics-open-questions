#!/usr/bin/env python3
"""Build a deterministic standalone Palomar source archive.

Run only after source synchronization, independent checks and PDF review.
The archive is prepared for later verification; this script never submits it.
"""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT=Path(__file__).resolve().parents[1]
SKIP={"submission.zip","submission.zip.sha256","SHA256SUMS"}
SUFFIX_SKIP={".aux",".log",".out",".fls",".fdb_latexmk",".synctex.gz",".pyc"}


def main():
    assert (ROOT/"docs/paper.pdf").exists(),"Build and visually review docs/paper.pdf first"
    if not (ROOT/"LICENSE").exists():
        (ROOT/"LICENSE").write_bytes((ROOT.parent/"LICENSE").read_bytes())
    data={"question_id":"svdquartets.2","project_path":"lean",
          "challenge_module":"TripleCalibration.Challenge",
          "solution_module":"TripleCalibration.Solution",
          "comparator":"lean/palomar/TripleCalibration/comparator.json",
          "formalization_metadata":"lean/palomar/TripleCalibration/formalization.yaml",
          "paper":"docs/paper.pdf","archive":"submission.zip",
          "archive_checksum":"submission.zip.sha256","manifest":"SHA256SUMS",
          "target_count":19,"verification":"source reviewed; uncompiled; kernel and Comparator gates pending",
          "submission_status":"prepared; no external submission"}
    (ROOT/"SUBMISSION.json").write_text(json.dumps(data,indent=2)+"\n")
    files=sorted(p for p in ROOT.rglob("*") if p.is_file()
                 and p.name not in SKIP and p.suffix not in SUFFIX_SKIP
                 and not any(x in p.parts for x in ["__pycache__",".lake"]))
    manifest="".join(hashlib.sha256(p.read_bytes()).hexdigest()+"  "+p.relative_to(ROOT).as_posix()+"\n"
                     for p in files)
    (ROOT/"SHA256SUMS").write_text(manifest)
    files.append(ROOT/"SHA256SUMS")
    with zipfile.ZipFile(ROOT/"submission.zip","w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(files):
            info=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),date_time=(2000,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16
            z.writestr(info,p.read_bytes())
    digest=hashlib.sha256((ROOT/"submission.zip").read_bytes()).hexdigest()
    (ROOT/"submission.zip.sha256").write_text(digest+"  submission.zip\n")
    with zipfile.ZipFile(ROOT/"submission.zip") as z:
        for p in files:
            assert z.read(p.relative_to(ROOT).as_posix())==p.read_bytes()
    print(f"Archive: {len(files)} entries; sha256 {digest}")


if __name__=="__main__":
    main()
