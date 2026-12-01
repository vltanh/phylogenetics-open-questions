#!/usr/bin/env python3
"""Build and verify a deterministic, standalone Palomar source archive."""
import hashlib
import json
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"submission.zip", "submission.zip.sha256", "submission.manifest.json"}
SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz", ".pyc"}
required = ["docs/paper.pdf", "lean/palomar/Ambiguity/formalization.yaml",
            "lean/palomar/Ambiguity/Challenge.lean", "lean/palomar/Ambiguity/Solution.lean",
            "checks/static-results.json", "checks/results.json", "LICENSE"]
for name in required:
    if not (ROOT/name).is_file():
        raise SystemExit(f"Missing deliverable: {name}")
files = [p for p in sorted(ROOT.rglob("*")) if p.is_file()
         and p.name not in EXCLUDE and p.suffix not in SUFFIXES
         and not any(z in {"__pycache__", ".lake", "tmp"} for z in p.parts)]
manifest = {str(p.relative_to(ROOT)): {"bytes": p.stat().st_size,
            "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in files}
manifest_bytes = (json.dumps(manifest, indent=2)+"\n").encode()
(ROOT/"submission.manifest.json").write_bytes(manifest_bytes)
with zipfile.ZipFile(ROOT/"submission.zip", "w", compression=zipfile.ZIP_DEFLATED) as archive:
    for p in files:
        info = zipfile.ZipInfo(str(p.relative_to(ROOT)), (2026,11,29,0,0,0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        archive.writestr(info, p.read_bytes())
    info = zipfile.ZipInfo("submission.manifest.json", (2026,11,29,0,0,0))
    info.compress_type = zipfile.ZIP_DEFLATED
    archive.writestr(info, manifest_bytes)
with zipfile.ZipFile(ROOT/"submission.zip") as archive:
    for name, meta in manifest.items():
        payload = archive.read(name)
        assert len(payload) == meta["bytes"]
        assert hashlib.sha256(payload).hexdigest() == meta["sha256"]
digest = hashlib.sha256((ROOT/"submission.zip").read_bytes()).hexdigest()
(ROOT/"submission.zip.sha256").write_text(digest+"  submission.zip\n")
print(json.dumps({"files":len(files)+1,"sha256":digest,"archive":"submission.zip"}))
