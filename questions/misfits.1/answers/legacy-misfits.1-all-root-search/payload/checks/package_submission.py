#!/usr/bin/env python3
"""Deterministically package this question, with a source-member hash manifest."""
from hashlib import sha256
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OMIT = {"submission.zip", "submission.sha256", "submission-manifest.json"}
SUFFIXES = {".aux", ".log", ".out", ".toc", ".synctex.gz", ".pyc"}
members = []
for path in sorted(ROOT.rglob("*")):
    if not path.is_file() or path.name in OMIT:
        continue
    relative = path.relative_to(ROOT)
    if any(p in {".lake", "__pycache__", ".git", "rendered"} for p in relative.parts):
        continue
    if path.suffix in SUFFIXES:
        continue
    members.append((str(relative), path.read_bytes()))
assert any(p == "docs/paper.pdf" for p, _ in members), "Render and inspect the manuscript first"
manifest = {"format": 1, "question": "misfits.1",
            "members": [{"path": path, "sha256": sha256(data).hexdigest(), "bytes": len(data)}
                        for path, data in members]}
manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode()
(ROOT / "submission-manifest.json").write_bytes(manifest_bytes)
with zipfile.ZipFile(ROOT / "submission.zip", "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
    for path, data in members + [("submission-manifest.json", manifest_bytes)]:
        info = zipfile.ZipInfo(ROOT.name + "/" + path, (1980, 1, 1, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
digest = sha256((ROOT / "submission.zip").read_bytes()).hexdigest()
(ROOT / "submission.sha256").write_text(digest + "  submission.zip\n")
with zipfile.ZipFile(ROOT / "submission.zip") as archive:
    for path, data in members:
        assert archive.read(ROOT.name + "/" + path) == data
print(f"{len(members)} source members byte-checked; SHA-256 {digest}")
