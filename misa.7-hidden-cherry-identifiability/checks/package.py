#!/usr/bin/env python3
"""Create a deterministic source archive with an internally checked SHA-256 manifest."""
from __future__ import annotations

import gzip
import hashlib
import io
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARCHIVE = ROOT / "submission.tar.gz"
MANIFEST = ROOT / "SHA256SUMS"


def included(path: Path) -> bool:
    relative = path.relative_to(ROOT)
    return (path.is_file() and path not in (ARCHIVE, MANIFEST)
            and "__pycache__" not in relative.parts and ".lake" not in relative.parts
            and path.suffix not in (".pyc", ".aux", ".log", ".out"))


def main() -> None:
    files = sorted((p for p in ROOT.rglob("*") if included(p)), key=lambda p: p.relative_to(ROOT).as_posix())
    entries = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    MANIFEST.write_text("".join(f"{digest}  {name}\n" for name, digest in entries.items()))
    payload = io.BytesIO()
    with tarfile.open(fileobj=payload, mode="w") as archive:
        for path in files + [MANIFEST]:
            content = path.read_bytes()
            info = tarfile.TarInfo(f"{ROOT.name}/{path.relative_to(ROOT).as_posix()}")
            info.size = len(content)
            info.mtime = 0
            info.mode = 0o644
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            archive.addfile(info, io.BytesIO(content))
    with ARCHIVE.open("wb") as target:
        with gzip.GzipFile(filename="", mode="wb", fileobj=target, mtime=0) as zipped:
            zipped.write(payload.getvalue())
    with tarfile.open(ARCHIVE, mode="r:gz") as archive:
        assert len(archive.getmembers()) == len(entries) + 1
        for name, expected in entries.items():
            stream = archive.extractfile(f"{ROOT.name}/{name}")
            assert stream is not None
            assert hashlib.sha256(stream.read()).hexdigest() == expected, name
    print(f"Packaged and checksum-verified {len(entries)} files plus SHA256SUMS: {ARCHIVE.name}")


if __name__ == "__main__":
    main()
