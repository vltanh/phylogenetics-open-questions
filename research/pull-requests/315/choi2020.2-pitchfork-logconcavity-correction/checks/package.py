#!/usr/bin/env python3
"""Build/check a deterministic standalone archive. Does not run Lean."""
from pathlib import Path
import argparse
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}


def included(path):
    relative = path.relative_to(ROOT)
    return (
        path.is_file()
        and path.name not in EXCLUDED
        and not any(x in relative.parts for x in [".git", ".lake", "__pycache__"])
        and path.suffix not in [".aux", ".log", ".out", ".fls", ".fdb_latexmk"]
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = sorted((p for p in ROOT.rglob("*") if included(p)),
                   key=lambda p: str(p.relative_to(ROOT)))
    manifest = "".join(
        hashlib.sha256(p.read_bytes()).hexdigest() + "  " + str(p.relative_to(ROOT)) + "\n"
        for p in files
    )
    manifest_path = ROOT / "checks/MANIFEST.sha256"
    archive_path = ROOT / "submission.zip"
    if args.check:
        assert manifest_path.read_text() == manifest, "payload manifest differs"
        with zipfile.ZipFile(archive_path) as archive:
            assert archive.testzip() is None
            expected = {str(p.relative_to(ROOT)) for p in files} | {"checks/MANIFEST.sha256"}
            assert set(archive.namelist()) == expected
            for path in files + [manifest_path]:
                assert archive.read(str(path.relative_to(ROOT))) == path.read_bytes()
        expected_hash = hashlib.sha256(archive_path.read_bytes()).hexdigest() + "  submission.zip\n"
        assert (ROOT / "submission.sha256").read_text() == expected_hash
    else:
        manifest_path.write_text(manifest)
        with zipfile.ZipFile(archive_path, "w", compression=zipfile.ZIP_DEFLATED,
                             compresslevel=9) as archive:
            for path in files + [manifest_path]:
                info = zipfile.ZipInfo(str(path.relative_to(ROOT)),
                                       date_time=(2026, 11, 29, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                archive.writestr(info, path.read_bytes())
        (ROOT / "submission.sha256").write_text(
            hashlib.sha256(archive_path.read_bytes()).hexdigest() + "  submission.zip\n")
    print(("Verified" if args.check else "Created")
          + f" standalone archive with {len(files)} source/artifact files.")


if __name__ == "__main__":
    main()
