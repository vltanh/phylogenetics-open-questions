#!/usr/bin/env python3
"""Build a deterministic submission archive and a SHA-256 deliverable manifest."""
import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_NAMES = {"MANIFEST.json", "submission.zip"}
EXCLUDED_PARTS = {"__pycache__", ".lake", ".git"}
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk"}


def main():
    paths = [
        p for p in sorted(ROOT.rglob("*"))
        if p.is_file() and p.name not in EXCLUDED_NAMES
        and not EXCLUDED_PARTS.intersection(p.relative_to(ROOT).parts)
        and p.suffix not in EXCLUDED_SUFFIXES
    ]
    manifest = {
        "question": "shekhar2018.4",
        "status": "Partial",
        "verification": "source-reviewed Lean draft; uncompiled",
        "files": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                  for p in paths},
    }
    manifest_path = ROOT / "MANIFEST.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    with zipfile.ZipFile(ROOT / "submission.zip", "w", zipfile.ZIP_DEFLATED) as archive:
        for path in paths + [manifest_path]:
            info = zipfile.ZipInfo(str(Path(ROOT.name) / path.relative_to(ROOT)))
            info.date_time = (2026, 11, 29, 0, 0, 0)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            archive.writestr(info, path.read_bytes())
    print(json.dumps({"manifest_files": len(paths),
                      "archive_bytes": (ROOT / "submission.zip").stat().st_size,
                      "archive_sha256": hashlib.sha256((ROOT / "submission.zip").read_bytes()).hexdigest()},
                     indent=2))


if __name__ == "__main__":
    main()
