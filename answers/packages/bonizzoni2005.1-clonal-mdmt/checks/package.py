#!/usr/bin/env python3
"""Create a self-contained, deterministic source snapshot for handoff."""
from pathlib import Path
import gzip
import hashlib
import io
import tarfile

ROOT = Path(__file__).resolve().parents[1]
SKIP_SUFFIXES = {".aux", ".log", ".out", ".toc", ".pyc"}


def main():
    destination = ROOT / "submission"
    destination.mkdir(exist_ok=True)
    files = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and p.suffix not in SKIP_SUFFIXES
                   and not {"submission", ".lake", "__pycache__"}.intersection(p.relative_to(ROOT).parts))
    hashes = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n"
                     for p in files)
    (destination / "SHA256SUMS").write_text(hashes)
    tar_data = io.BytesIO()
    with tarfile.open(fileobj=tar_data, mode="w", format=tarfile.PAX_FORMAT) as archive:
        for p in files:
            data = p.read_bytes()
            info = tarfile.TarInfo(f"ClonalMDMT/{p.relative_to(ROOT)}")
            info.size = len(data)
            info.mtime = 0
            info.mode = 0o644
            archive.addfile(info, io.BytesIO(data))
        data = hashes.encode()
        info = tarfile.TarInfo("ClonalMDMT/SHA256SUMS")
        info.size = len(data)
        info.mtime = 0
        info.mode = 0o644
        archive.addfile(info, io.BytesIO(data))
    out = destination / "ClonalMDMT-source.tar.gz"
    with out.open("wb") as stream:
        with gzip.GzipFile(filename="", fileobj=stream, mode="wb", mtime=0) as gz:
            gz.write(tar_data.getvalue())
    print(f"Packaged {len(files)} source files; archive SHA256 {hashlib.sha256(out.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
