#!/usr/bin/env python3
"""Build and verify a reproducible source/PDF archive; no Lean execution."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parent.parent
EXCLUDED = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256"}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    paths = [p for p in sorted(ROOT.rglob("*")) if p.is_file()
             and p.name not in EXCLUDED
             and not {".lake", "__pycache__"}.intersection(p.parts)
             and p.suffix not in {".aux", ".log", ".out", ".pyc"}]
    manifest = "".join(f"{digest(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n"
                       for p in paths)
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in paths + [ROOT / "MANIFEST.sha256"]:
            name = f"{ROOT.name}/{p.relative_to(ROOT).as_posix()}"
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    checksum = digest(archive.read_bytes())
    (ROOT / "submission.zip.sha256").write_text(f"{checksum}  submission.zip\n")
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert len(z.namelist()) == len(paths) + 1
        for p in paths:
            assert z.read(f"{ROOT.name}/{p.relative_to(ROOT).as_posix()}") == p.read_bytes()
    print(f"Verified {len(paths)} source/PDF files plus manifest; archive SHA-256 {checksum}")

if __name__ == "__main__":
    main()
