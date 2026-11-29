#!/usr/bin/env python3
"""Build a deterministic submission archive; never invokes Lean or submits it."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"submission.zip", "SHA256SUMS.json", "__pycache__", ".lake"}
INTERMEDIATES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"}


def main():
    paths = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and not any(part in EXCLUDED for part in p.relative_to(ROOT).parts)
                   and p.suffix not in INTERMEDIATES)
    manifest = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in paths}
    (ROOT / "SHA256SUMS.json").write_text(json.dumps(manifest, indent=2) + "\n")
    paths.append(ROOT / "SHA256SUMS.json")
    archive_path = ROOT / "submission.zip"
    with zipfile.ZipFile(archive_path, "w", zipfile.ZIP_DEFLATED) as archive:
        for p in paths:
            info = zipfile.ZipInfo(str(p.relative_to(ROOT)), (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive_path) as archive:
        for p in paths:
            assert archive.read(str(p.relative_to(ROOT))) == p.read_bytes()
    print(f"Packaged {len(paths)} files; project path: lean. Kernel checking and submission remain pending.")


if __name__ == "__main__":
    main()
