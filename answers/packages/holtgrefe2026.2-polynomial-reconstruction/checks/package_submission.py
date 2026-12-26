"""Build a deterministic source archive or compare its members byte for byte."""

import argparse
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ARCHIVE = ROOT / 'submission/palomar-submission.tar.gz'
SIDE = ARCHIVE.parent / 'SHA256SUMS'
PREFIX = 'holtgrefe2026.2-polynomial-reconstruction/'


def expected():
    paths = [ROOT / "README.md", ROOT / "reconstruct.py"]
    for folder in ("checks", "docs", "lean", "examples"):
        paths.extend(p for p in (ROOT / folder).rglob("*") if p.is_file()
                     and not {".lake", ".git", "__pycache__"}.intersection(p.parts))
    data = {PREFIX + p.relative_to(ROOT).as_posix(): p.read_bytes() for p in paths}
    data[PREFIX + "LICENSE"] = (ROOT / "LICENSE").read_bytes()
    return dict(sorted(data.items()))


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
        ARCHIVE.parent.mkdir(exist_ok=True)
        build(data)
        SIDE.write_text(sha256(ARCHIVE.read_bytes()).hexdigest() + '  ' + ARCHIVE.name + '\n')
    with tarfile.open(ARCHIVE, mode="r:gz") as archive:
        assert archive.getnames() == list(data)
        for entry in archive:
            assert entry.isfile()
            assert archive.extractfile(entry).read() == data[entry.name]
    digest = sha256(ARCHIVE.read_bytes()).hexdigest()
    assert SIDE.read_text() == digest + '  ' + ARCHIVE.name + '\n'
    print(digest, ARCHIVE.name)


if __name__ == "__main__":
    main()
