#!/usr/bin/env python3
"""Build the deterministic review/submission archive from the current files."""
from __future__ import annotations

import hashlib
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission"
ARCHIVE = OUT / "GeneralRF-submission.zip"
EXCLUDE_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc", ".tmp"}


def payload_files() -> list[Path]:
    return sorted(
        p for p in ROOT.rglob("*")
        if p.is_file()
        and p not in {ARCHIVE, OUT / "SHA256SUMS"}
        and not any(part in {"__pycache__", ".lake"} for part in p.relative_to(ROOT).parts)
        and p.suffix not in EXCLUDE_SUFFIXES
    )


def main() -> None:
    files = payload_files()
    with ZipFile(ARCHIVE, "w", compression=ZIP_DEFLATED, compresslevel=9) as bundle:
        for path in files:
            name = f"{ROOT.name}/{path.relative_to(ROOT).as_posix()}"
            info = ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            bundle.writestr(info, path.read_bytes(), compresslevel=9)
    hashes = []
    for path in files + [ARCHIVE]:
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        hashes.append(f"{digest}  {path.relative_to(ROOT).as_posix()}")
    (OUT / "SHA256SUMS").write_text("\n".join(hashes) + "\n")
    print(f"Built {ARCHIVE.name}: {len(files)} files, {ARCHIVE.stat().st_size} bytes")


if __name__ == "__main__":
    main()
