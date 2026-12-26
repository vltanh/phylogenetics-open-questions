"""Build a deterministic source archive or compare its members byte for byte."""

import argparse
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ARCHIVE = ROOT / "palomar-alignment-block-information.tar.gz"


def expected():
    return {p.relative_to(LEAN).as_posix(): p.read_bytes() for p in sorted(LEAN.rglob("*"))
            if p.is_file() and not {".lake", ".git", "__pycache__"}.intersection(p.parts)}


def build(data):
    with ARCHIVE.open("wb") as out, GzipFile(filename="", fileobj=out, mode="wb", mtime=0) as gz:
        with tarfile.open(mode="w", fileobj=gz, format=tarfile.GNU_FORMAT) as archive:
            for name, content in data.items():
                entry = tarfile.TarInfo(name)
                entry.mode = 0o644
                entry.size = len(content)
                archive.addfile(entry, BytesIO(content))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true")
    opts = parser.parse_args()
    data = expected()
    if opts.build:
        build(data)
    with tarfile.open(ARCHIVE, mode="r:gz") as archive:
        assert archive.getnames() == list(data)
        for entry in archive:
            assert entry.isfile()
            assert archive.extractfile(entry).read() == data[entry.name]
    print(sha256(ARCHIVE.read_bytes()).hexdigest(), ARCHIVE.name)


if __name__ == "__main__":
    main()
