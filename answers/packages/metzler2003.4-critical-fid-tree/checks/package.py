"""Reproduce the standalone source ZIP and its checksum."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
PREFIX = "CriticalFID-source"
ARCHIVE = ROOT / "palomar-source.zip"
CHECKSUM = ROOT / "palomar-source.zip.sha256"


def create_archive():
    paths = [ROOT / name for name in (".gitignore", "LEAN.md", "LICENSE", "README.md")]
    for directory in ("checks", "docs", "lean"):
        paths.extend(
            path for path in (ROOT / directory).rglob("*")
            if path.is_file() and {".lake", "__pycache__"}.isdisjoint(path.parts)
        )
    files = {path.relative_to(ROOT).as_posix(): path.read_bytes() for path in sorted(paths)}
    inventory = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name, data in files.items())
    files["SHA256SUMS"] = inventory.encode()

    stream = BytesIO()
    with ZipFile(stream, mode="w") as archive:
        for name, data in sorted(files.items()):
            entry = ZipInfo(f"{PREFIX}/{name}")
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    return stream.getvalue()


def main():
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    archive = create_archive()
    total = f"{sha256(archive).hexdigest()}  {ARCHIVE.name}\n"
    if options.check:
        assert ARCHIVE.read_bytes() == archive, "Archive differs from package sources"
        assert CHECKSUM.read_text() == total, "Archive checksum differs"
    else:
        ARCHIVE.write_bytes(archive)
        CHECKSUM.write_text(total)
    print("Standalone ZIP and checksum match the source.")


if __name__ == "__main__":
    main()
