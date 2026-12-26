#!/usr/bin/env python3
"""Build a deterministic Palomar source bundle."""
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
entries["README.md"] = (ROOT / "README.md").read_bytes()
entries["PROJECT.md"] = (OUT / "README.md").read_bytes()
manifest = {"project_root_in_archive": ".",
            "comparators": sorted(k for k in entries if k.endswith("/comparator.json")),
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
compact = OUT / "all-orders" / "all-orders-palomar.zip"
with zipfile.ZipFile(compact, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for name,data in sorted(entries.items()):
        if name.startswith("docs/audit/") or name=="SOURCE-MANIFEST.json":
            continue
        info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        z.writestr(info,data)
with zipfile.ZipFile(compact) as z:
    assert z.testzip() is None and all(z.read(n)==entries[n] for n in z.namelist())
result = {"archive": compact.name, "sha256": hashlib.sha256(compact.read_bytes()).hexdigest(),
          "project_root_in_archive": ".", "comparators": manifest["comparators"]}
(compact.parent / "verification.json").write_text(json.dumps(result,indent=2)+"\n")
(OUT / "SHA256SUMS").write_text("".join(
    f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.relative_to(OUT)}\n"
    for path in [archive, OUT / "source-manifest.json", compact, compact.parent / "verification.json"]))
print(json.dumps(manifest["comparators"]))
