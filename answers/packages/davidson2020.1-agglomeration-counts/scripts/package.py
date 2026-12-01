#!/usr/bin/env python3
"""Build a reproducible submission archive without running Lean or submitting it."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_DIRS = {".lake", "__pycache__", "rendered"}
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".toc", ".pyc"}


def main():
    output = ROOT / "submission.zip"
    files = [p for p in ROOT.rglob("*") if p.is_file() and p != output
             and not EXCLUDED_DIRS.intersection(p.relative_to(ROOT).parts)
             and p.suffix not in EXCLUDED_SUFFIXES]
    with ZipFile(output, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for path in sorted(files):
            info = ZipInfo(str(Path(ROOT.name) / path.relative_to(ROOT)), (2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            archive.writestr(info, path.read_bytes())
    print(f"Prepared {output.name}: {len(files)} files; no submission made.")


if __name__ == "__main__":
    main()
