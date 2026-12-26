#!/usr/bin/env python3
"""Create a deterministic review/submission archive and verify every digest."""

import gzip
import hashlib
import io
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUBMISSION = ROOT / "submission"
ARCHIVE = SUBMISSION / "palomar-package.tar.gz"
MANIFEST = SUBMISSION / "SHA256SUMS"
CHECKSUM = SUBMISSION / "palomar-package.sha256"


def included(path):
    rel = path.relative_to(ROOT)
    if any(x in rel.parts for x in (".lake", "__pycache__", ".git")):
        return False
    if path in (ARCHIVE, MANIFEST, CHECKSUM):
        return False
    if rel.parts[0] == "docs" and path.suffix in (
        ".aux", ".log", ".out", ".fls", ".fdb_latexmk"
    ):
        return False
    return path.is_file()


def main():
    SUBMISSION.mkdir(exist_ok=True)
    files = sorted(p for p in ROOT.rglob("*") if included(p))
    rows = []
    for path in files:
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        rows.append(f"{digest}  {path.relative_to(ROOT).as_posix()}")
    MANIFEST.write_text("\n".join(rows) + "\n")
    files.append(MANIFEST)
    with ARCHIVE.open("wb") as raw:
        with gzip.GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as zipped:
            with tarfile.open(fileobj=zipped, mode="w") as tar:
                for path in sorted(files):
                    data = path.read_bytes()
                    member = tarfile.TarInfo(ROOT.name + "/" + path.relative_to(ROOT).as_posix())
                    member.size = len(data)
                    member.mode = 0o644
                    member.mtime = 0
                    tar.addfile(member, io.BytesIO(data))
    digest = hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()
    CHECKSUM.write_text(f"{digest}  {ARCHIVE.name}\n")
    with tarfile.open(ARCHIVE, "r:gz") as tar:
        expected = {ROOT.name + "/" + p.relative_to(ROOT).as_posix() for p in files}
        assert set(tar.getnames()) == expected
        for path in files:
            name = ROOT.name + "/" + path.relative_to(ROOT).as_posix()
            assert tar.extractfile(name).read() == path.read_bytes(), name
        for row in rows:
            wanted, name = row.split("  ", 1)
            assert hashlib.sha256(tar.extractfile(ROOT.name + "/" + name).read()).hexdigest() == wanted
    print(f"PASS: {len(files)-1} payload files + manifest; archive content/digests verified")
    print(f"Archive SHA-256: {digest}")


if __name__ == "__main__":
    main()
