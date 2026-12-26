#!/usr/bin/env python3
"""Build the reproducible one-question submission archive and SHA-256 manifest."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import json

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"submission.zip", "MANIFEST.json"}
SUFFIXES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"}
files = sorted(p for p in ROOT.rglob("*") if p.is_file()
               and p.name not in EXCLUDED and p.suffix not in SUFFIXES
               and "__pycache__" not in p.parts and ".lake" not in p.parts)
manifest = {"question":"rhodes2020.8", "status":"Partial",
            "verification":"Lean build and axiom audit passed for the library and Solution",
            "files":{str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                     for p in files}}
mpath = ROOT / "MANIFEST.json"
mpath.write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
with ZipFile(ROOT / "submission.zip", "w", compression=ZIP_DEFLATED) as archive:
    for path in files + [mpath]:
        info = ZipInfo(str(path.relative_to(ROOT)), date_time=(2026,11,29,0,0,0))
        info.compress_type = ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        archive.writestr(info,path.read_bytes())
print(f"Packed {len(files)+1} files; manifest hashes {len(files)} source/artifact files")
