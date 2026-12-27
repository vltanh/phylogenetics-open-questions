#!/usr/bin/env python3
"""Package the pinned Lean sources and the companion manuscript deterministically."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
import gzip
import json
import subprocess
import sys
import tarfile


ROOT = Path(__file__).resolve().parents[1]
SOURCE = "CuttableEncoding-source.tar.gz"
BUNDLE = "submission.zip"
MANIFEST = "MANIFEST.json"
CHECKSUM = BUNDLE + ".sha256"
SKIP = {".lake", ".git", ".venv", "__pycache__", "rendered", "tmp"}
SUFFIXES = (".pyc", ".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz")


def payload():
    paths = [ROOT / p for p in ("LICENSE", "README.md", "SUBMISSION.md")]
    for folder in ("checks", "docs", "lean", "src"):
        paths.extend(p for p in (ROOT / folder).rglob("*")
                     if not SKIP.intersection(p.relative_to(ROOT).parts)
                     and p.is_file() and not p.name.endswith(SUFFIXES))
    data = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(paths)}
    for member in ("docs/paper.pdf", "docs/paper.tex", "docs/RESEARCH.md",
                   "docs/FORMALIZATION.md", "checks/verify.py", "lean/lean-toolchain",
                   "lean/lakefile.toml", "lean/lake-manifest.json",
                   "lean/palomar/CuttableEncoding/formalization.yaml"):
        if not data.get(member):
            raise SystemExit("Missing or empty " + member)
    subprocess.run([sys.executable, "-B", "lean/scripts/sync_targets.py", "--check"],
                   cwd=ROOT, check=True)
    return data


def digest(data):
    return sha256(data).hexdigest()


def source_members(data):
    return {"CuttableEncoding/" + name.removeprefix("lean/"): value
            for name, value in data.items() if name.startswith("lean/")}


def source_archive(members):
    buf = BytesIO()
    with gzip.GzipFile(filename="", fileobj=buf, mode="wb", mtime=0) as out:
        with tarfile.open(fileobj=out, mode="w") as archive:
            for name, content in members.items():
                entry = tarfile.TarInfo(name)
                entry.size = len(content)
                entry.mode = 0o644
                archive.addfile(entry, BytesIO(content))
    return buf.getvalue()


def manifest(data):
    result = {
        "format": 1,
        "verification": ("Lean proofs of covered core reconstruction, quartet and weighted "
                         "distance collisions, unit distance collisions, and reconstruction "
                         "from normalized quarnet observations. See docs/FORMALIZATION.md."),
        "files": [{"path": name, "bytes": len(content), "sha256": digest(content)}
                  for name, content in sorted(data.items())],
    }
    return (json.dumps(result, indent=2, ensure_ascii=False) + "\n").encode()


def write_zip(data):
    with ZipFile(ROOT / BUNDLE, "w") as archive:
        for name, content in sorted(data.items()):
            stamp = ZipInfo(name, (2026, 12, 4, 0, 0, 0))
            stamp.create_system = 3
            stamp.external_attr = 0o100644 << 16
            archive.writestr(stamp, content, compress_type=ZIP_DEFLATED, compresslevel=9)


def build(verify):
    data = payload()
    members = source_members(data)
    if not verify:
        (ROOT / SOURCE).write_bytes(source_archive(members))
    with tarfile.open(ROOT / SOURCE, "r:gz") as archive:
        if archive.getnames() != list(members):
            raise SystemExit("Standalone source paths differ")
        for entry in archive.getmembers():
            if not entry.isfile() or archive.extractfile(entry).read() != members[entry.name]:
                raise SystemExit("Standalone source differs at " + entry.name)
    data[SOURCE] = (ROOT / SOURCE).read_bytes()
    data[MANIFEST] = manifest(data)
    if not verify:
        (ROOT / MANIFEST).write_bytes(data[MANIFEST])
        write_zip(data)
    if (ROOT / MANIFEST).read_bytes() != data[MANIFEST]:
        raise SystemExit("Manifest mismatch")
    with ZipFile(ROOT / BUNDLE) as archive:
        if archive.namelist() != sorted(data):
            raise SystemExit("Submission paths differ")
        for name, content in data.items():
            if archive.read(name) != content:
                raise SystemExit("Submission differs at " + name)
    checksum = digest((ROOT / BUNDLE).read_bytes()) + "  " + BUNDLE + "\n"
    if not verify:
        (ROOT / CHECKSUM).write_text(checksum)
    if (ROOT / CHECKSUM).read_text() != checksum:
        raise SystemExit("Checksum mismatch")
    print(checksum, end="")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without writing")
    build(parser.parse_args().check)
