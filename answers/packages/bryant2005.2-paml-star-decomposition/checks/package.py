"""Rebuild or verify the deterministic standalone source archive."""

from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tarfile import TarInfo, open as tar_open


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission" / "palomar-source.tar.gz"
CHECKSUM = ARCHIVE.parent / "SHA256SUMS"


def build_archive():
    inputs = [ROOT / "README.md"]
    for name in ("lean", "docs", "checks"):
        inputs.extend(path for path in (ROOT / name).rglob("*")
                      if path.is_file() and not ({".lake", "__pycache__"} & set(path.parts)))
    raw = BytesIO()
    with GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as stream:
        with tar_open(fileobj=stream, mode="w") as archive:
            for path in sorted(inputs):
                content = path.read_bytes()
                entry = TarInfo(f"{ROOT.name}/{path.relative_to(ROOT).as_posix()}")
                entry.size = len(content)
                entry.mode = 0o644
                archive.addfile(entry, BytesIO(content))
    return raw.getvalue()


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    source = build_archive()
    checksum = f"{sha256(source).hexdigest()}  {ARCHIVE.name}\n"
    if options.check:
        assert ARCHIVE.read_bytes() == source, "Standalone archive differs from the source files"
        assert CHECKSUM.read_text() == checksum, "Standalone archive checksum differs"
    else:
        ARCHIVE.parent.mkdir(exist_ok=True)
        ARCHIVE.write_bytes(source)
        CHECKSUM.write_text(checksum)
    print("Standalone archive and checksum agree.")
