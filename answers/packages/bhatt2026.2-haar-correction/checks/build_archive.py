#!/usr/bin/env python3
"""Create a deterministic Palomar review archive and SHA-256 manifests."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"palomar-submission.zip", "palomar-submission.sha256", "SHA256SUMS"}


def included(path):
    return path.is_file() and path.name not in EXCLUDE and \
        not any(p in {"__pycache__", ".lake"} for p in path.relative_to(ROOT).parts)


def main():
    files = sorted(p for p in ROOT.rglob("*") if included(p))
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    manifest = ROOT / "SHA256SUMS"
    manifest.write_text("".join(f"{digest(p)}  {p.relative_to(ROOT).as_posix()}\n" for p in files))
    archive = ROOT / "palomar-submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files + [manifest]):
            info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, p.read_bytes())
    checksum = digest(archive)
    (ROOT / "palomar-submission.sha256").write_text(checksum + "  palomar-submission.zip\n")
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == {p.relative_to(ROOT).as_posix() for p in files + [manifest]}
        for p in files + [manifest]:
            assert z.read(p.relative_to(ROOT).as_posix()) == p.read_bytes()
    print(f"Verified {len(files) + 1} archive entries; SHA256 {checksum}")


if __name__ == "__main__":
    main()
