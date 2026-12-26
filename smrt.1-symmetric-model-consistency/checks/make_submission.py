#!/usr/bin/env python3
"""Build or byte-check a deterministic, self-contained submission archive."""
from pathlib import Path
import argparse
import gzip
import hashlib
import io
import json
import tarfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"}
EXCLUDED_NAMES = {"submission.tar.gz", "submission.sha256", "archive_manifest.json"}


def inputs():
    return [p for p in sorted(ROOT.rglob("*")) if p.is_file()
            and not ({".lake", ".git", "__pycache__"} & set(p.relative_to(ROOT).parts))
            and p.suffix not in EXCLUDED_SUFFIXES and p.name not in EXCLUDED_NAMES]


def build():
    files = inputs()
    manifest = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    mb = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    out = io.BytesIO()
    with gzip.GzipFile(filename="", fileobj=out, mode="wb", mtime=0) as zipped:
        with tarfile.open(fileobj=zipped, mode="w", format=tarfile.PAX_FORMAT) as tar:
            for path in files:
                data = path.read_bytes()
                item = tarfile.TarInfo(ROOT.name + "/" + str(path.relative_to(ROOT)))
                item.size, item.mode, item.mtime = len(data), 0o644, 0
                tar.addfile(item, io.BytesIO(data))
            item = tarfile.TarInfo(ROOT.name + "/checks/archive_manifest.json")
            item.size, item.mode, item.mtime = len(mb), 0o644, 0
            tar.addfile(item, io.BytesIO(mb))
    return out.getvalue(), mb, len(files)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    content, manifest, n = build()
    digest = hashlib.sha256(content).hexdigest()
    checksum = f"{digest}  submission.tar.gz\n"
    if args.check:
        assert (ROOT / "submission.tar.gz").read_bytes() == content
        assert (ROOT / "submission.sha256").read_text() == checksum
        assert (ROOT / "checks/archive_manifest.json").read_bytes() == manifest
    else:
        (ROOT / "submission.tar.gz").write_bytes(content)
        (ROOT / "submission.sha256").write_text(checksum)
        (ROOT / "checks/archive_manifest.json").write_bytes(manifest)
    print(f"{n} source files; deterministic archive SHA256 {digest}")


if __name__ == "__main__":
    main()
