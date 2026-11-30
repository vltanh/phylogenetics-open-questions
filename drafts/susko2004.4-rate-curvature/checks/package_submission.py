#!/usr/bin/env python3
"""Build and verify a deterministic Palomar handoff archive; no external submission."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}
BUILD_SUFFIXES = {".aux", ".fdb_latexmk", ".fls", ".log", ".out", ".pyc"}

def payload():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
        and not any(part in {".lake", "__pycache__", ".git"} for part in p.relative_to(ROOT).parts)
        and p.name not in EXCLUDED and p.suffix not in BUILD_SUFFIXES
        and p.relative_to(ROOT).as_posix() != "docs/curvature-example.png")

def main():
    files = payload()
    manifest = ROOT / "MANIFEST.sha256"
    manifest.write_text("".join(sha256(p.read_bytes()).hexdigest() + "  "
        + p.relative_to(ROOT).as_posix() + "\n" for p in files))
    files.append(manifest)
    archive = ROOT / "submission.zip"
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files):
            info = ZipInfo(ROOT.name + "/" + p.relative_to(ROOT).as_posix(),
                           date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compresslevel=9)
    with ZipFile(archive) as z:
        assert z.testzip() is None
        assert len(z.namelist()) == len(files)
        for p in files:
            assert z.read(ROOT.name + "/" + p.relative_to(ROOT).as_posix()) == p.read_bytes()
    (ROOT / "submission.sha256").write_text(sha256(archive.read_bytes()).hexdigest()
                                          + "  submission.zip\n")
    print(f"Verified archive: {len(files)} files, {archive.stat().st_size} bytes.")

if __name__ == "__main__":
    main()
