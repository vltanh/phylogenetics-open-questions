#!/usr/bin/env python3
"""Make one reproducible question-directory archive; no network actions."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
SKIP_PARTS = {".git", ".lake", "__pycache__"}
SKIP_SUFFIXES = {".aux", ".log", ".out", ".pyc", ".png"}


def files():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and not SKIP_PARTS.intersection(p.relative_to(ROOT).parts)
                  and p.suffix not in SKIP_SUFFIXES
                  and p.name not in {"submission.zip", "SHA256SUMS"})


def main():
    paths = files()
    manifest = ROOT / "checks/SHA256SUMS"
    manifest.write_text("".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n" for p in paths))
    paths.append(manifest)
    with ZipFile(ROOT / "submission.zip", "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for p in sorted(paths):
            info = ZipInfo(str(Path(ROOT.name) / p.relative_to(ROOT)), (2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, p.read_bytes(), compresslevel=9)
    print(f"Packaged {len(paths)} files with source hashes; no upload or submission performed.")


if __name__ == "__main__":
    main()
