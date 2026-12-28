#!/usr/bin/env python3
"""Build a deterministic standalone source archive and per-file SHA-256 manifest."""
import gzip
import hashlib
import io
from pathlib import Path
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-submission.tar.gz"
MANIFEST = ROOT / "SHA256SUMS"


def included(path):
    relative = path.relative_to(ROOT)
    return (path.is_file() and path not in (ARCHIVE, MANIFEST) and
            not any(part in (".lake", "__pycache__", "tmp") for part in relative.parts) and
            path.suffix not in (".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"))


def main():
    subprocess.run(["python3", str(ROOT / "lean/scripts/sync_challenge_defs.py"), "--check"], check=True)
    files = sorted(path for path in ROOT.rglob("*") if included(path))
    MANIFEST.write_text("".join(
        f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.relative_to(ROOT).as_posix()}\n"
        for path in files))
    files.append(MANIFEST)
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w", format=tarfile.PAX_FORMAT) as tar:
        for path in sorted(files):
            info = tar.gettarinfo(str(path), arcname=f"{ROOT.name}/{path.relative_to(ROOT).as_posix()}")
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mtime = 0
            info.mode = 0o644
            with path.open("rb") as payload:
                tar.addfile(info, payload)
    ARCHIVE.write_bytes(gzip.compress(raw.getvalue(), mtime=0))
    with tarfile.open(ARCHIVE, "r:gz") as tar:
        entries = {m.name: m for m in tar.getmembers()}
        assert len(entries) == len(files)
        for path in files:
            name = f"{ROOT.name}/{path.relative_to(ROOT).as_posix()}"
            assert tar.extractfile(entries[name]).read() == path.read_bytes()
    print(f"Archive contains {len(files)} verified files: {ARCHIVE.name}")
    print("SHA-256:", hashlib.sha256(ARCHIVE.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
