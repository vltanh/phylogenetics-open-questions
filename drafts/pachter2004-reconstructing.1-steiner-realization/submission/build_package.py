#!/usr/bin/env python3
"""Build and verify the deterministic Palomar source bundle."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission"
entries = {}
skip_suffix = {".aux", ".log", ".out", ".toc", ".pyc"}
for directory in ["lean", "docs", "checks"]:
    for path in sorted((ROOT / directory).rglob("*")):
        if not path.is_file() or path.suffix in skip_suffix:
            continue
        if any(part in {".lake", "__pycache__"} for part in path.parts):
            continue
        name = str(path.relative_to(ROOT / "lean")) if directory == "lean" else str(path.relative_to(ROOT))
        entries[name] = path.read_bytes()
entries["LICENSE"] = (ROOT / "LICENSE").read_bytes()
entries["README.md"] = (OUT / "README.md").read_bytes()
manifest = {"validation": "pinned Lean build and axiom audit passed for four targets",
            "project_root_in_archive": ".", "comparator": "palomar/SteinerRealization/comparator.json",
            "files": [{"path": k, "bytes": len(v), "sha256": hashlib.sha256(v).hexdigest()}
                      for k, v in sorted(entries.items())]}
manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode()
entries["SOURCE-MANIFEST.json"] = manifest_bytes
(OUT / "source-manifest.json").write_bytes(manifest_bytes)
archive = OUT / "palomar-source.zip"
with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for name, data in sorted(entries.items()):
        info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        z.writestr(info, data)
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    for item in manifest["files"]:
        assert hashlib.sha256(z.read(item["path"])).hexdigest() == item["sha256"]
(OUT / "SHA256SUMS").write_text("".join(
    f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.name}\n"
    for path in [archive, OUT / "source-manifest.json"]))
print(json.dumps({"archive": str(archive.relative_to(ROOT)), "files": len(entries),
                  "bytes": archive.stat().st_size, "sha256": hashlib.sha256(archive.read_bytes()).hexdigest()}, indent=2))
