#!/usr/bin/env python3
"""Create a reproducible handoff archive, with no remote submission."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SKIP_PARTS = {".lake", "__pycache__", ".git"}
SKIP_NAMES = {"submission.zip", "submission.sha256", "submission-manifest.json"}
SKIP_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".synctex"}


def main():
    paths = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and not (SKIP_PARTS & set(p.relative_to(ROOT).parts))
                   and p.name not in SKIP_NAMES and p.suffix not in SKIP_SUFFIXES)
    entries = [{"path": str(p.relative_to(ROOT)), "bytes": p.stat().st_size,
                "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in paths]
    manifest = ROOT / "submission-manifest.json"
    manifest.write_text(json.dumps({"archive_root": ROOT.name, "files": entries}, indent=2) + "\n")
    paths.append(manifest)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in sorted(paths):
            info = zipfile.ZipInfo(ROOT.name + "/" + str(path.relative_to(ROOT)),
                                   date_time=(2026, 11, 30, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.sha256").write_text(f"{digest}  submission.zip\n")
    print(f"Wrote {len(paths)} files; archive SHA-256 {digest}")


if __name__ == "__main__":
    main()
