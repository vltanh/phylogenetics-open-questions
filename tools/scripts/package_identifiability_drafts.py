#!/usr/bin/env python3
"""Build deterministic source/PDF packages. This does not run a proof checker."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from check_identifiability_drafts import PACKAGES, ROOT, check_package


def package(name: str) -> dict:
    report = check_package(name)
    directory = ROOT / "drafts" / name
    excluded_suffixes = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"}
    files = [p for p in directory.rglob("*")
             if p.is_file() and p.name not in {"submission.zip", "submission.sha256"}
             and p.suffix not in excluded_suffixes
             and not any(part in {".lake", "__pycache__", "rendered"} for part in p.relative_to(directory).parts)]
    payload = {str(p.relative_to(directory)): p.read_bytes() for p in sorted(files)}
    payload.setdefault("LICENSE", (ROOT / "docs/LICENSE").read_bytes())
    payload["STATIC_CHECK.json"] = (json.dumps(report, indent=2) + "\n").encode()
    payload["MANIFEST.sha256"] = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {path}\n"
        for path, data in sorted(payload.items())
    ).encode()
    destination = directory / "submission.zip"
    with ZipFile(destination, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for path, data in sorted(payload.items()):
            info = ZipInfo(path, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data)
    # Verify byte identity with the source and the included manifest.
    with ZipFile(destination) as archive:
        assert archive.testzip() is None
        assert set(archive.namelist()) == set(payload)
        for path, data in payload.items():
            assert archive.read(path) == data
    digest = hashlib.sha256(destination.read_bytes()).hexdigest()
    directory.joinpath("submission.sha256").write_text(f"{digest}  submission.zip\n")
    return {"package": name, "archive_files": len(payload), "archive_sha256": digest}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", nargs="*", choices=PACKAGES)
    args = parser.parse_args()
    print(json.dumps([package(name) for name in (args.packages or PACKAGES)], indent=2))


if __name__ == "__main__":
    main()
