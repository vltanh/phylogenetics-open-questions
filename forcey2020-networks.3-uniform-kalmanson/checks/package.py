#!/usr/bin/env python3
"""Build a deterministic Palomar archive and SHA-256 manifest."""
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent.parent
ARCHIVE = ROOT / "palomar_submission.zip"
MANIFEST = ROOT / "SHA256SUMS"
EXCLUDED = {"__pycache__", ".lake", ".git"}
SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc"}


def files():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p not in (ARCHIVE, MANIFEST)
                  and not EXCLUDED.intersection(p.relative_to(ROOT).parts)
                  and p.suffix not in SUFFIXES)


if __name__ == "__main__":
    required = ["docs/paper.pdf", "lean/palomar/ResistanceKalmanson/formalization.yaml",
                "checks/results.json", "checks/source-audit.json"]
    for relative in required:
        if not (ROOT / relative).is_file():
            raise SystemExit(f"Missing deliverable: {relative}")
    selected = files()
    MANIFEST.write_text("".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
        for p in selected))
    with zipfile.ZipFile(ARCHIVE, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in selected + [MANIFEST]:
            info = zipfile.ZipInfo(f"{ROOT.name}/{path.relative_to(ROOT).as_posix()}",
                                   date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, path.read_bytes())
    digest = hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()
    print(f"{ARCHIVE.name}: {len(selected) + 1} files, {ARCHIVE.stat().st_size} bytes")
    print(f"SHA256 {digest}")
