#!/usr/bin/env python3
"""Build a deterministic Palomar source ZIP without dependency/build caches."""
from pathlib import Path
import hashlib
import json
import zipfile

root = Path(__file__).resolve().parents[1]
excluded = {"submission.zip", "SHA256SUMS.json", "__pycache__", ".lake"}
paths = sorted(p for p in root.rglob("*") if p.is_file()
               and not any(part in excluded for part in p.relative_to(root).parts)
               and p.suffix not in {".aux", ".log", ".out", ".toc", ".pyc"})
manifest = {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
(root / "SHA256SUMS.json").write_text(json.dumps(manifest, indent=2) + "\n")
paths.append(root / "SHA256SUMS.json")
with zipfile.ZipFile(root / "submission.zip", "w", zipfile.ZIP_DEFLATED) as archive:
    for p in paths:
        info = zipfile.ZipInfo(str(p.relative_to(root)), (2026, 11, 29, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        archive.writestr(info, p.read_bytes())
print(f"Packaged {len(paths)} files; project path: lean. Kernel verification remains pending.")
