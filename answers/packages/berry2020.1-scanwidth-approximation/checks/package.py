"""Rebuild or verify the deterministic standalone source ZIP."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-submission.zip"
CHECKSUM = ROOT / "palomar-submission.zip.sha256"


def build_archive():
    inputs = [ROOT / "README.md"]
    for name in ("lean", "docs", "checks"):
        inputs.extend(path for path in (ROOT / name).rglob("*")
                      if path.is_file() and not ({".lake", "__pycache__"} & set(path.parts)))
    raw = BytesIO()
    with ZipFile(raw, "w", ZIP_DEFLATED) as archive:
        for path in sorted(inputs):
            entry = ZipInfo(f"{ROOT.name}/{path.relative_to(ROOT).as_posix()}")
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), ZIP_DEFLATED, compresslevel=9)
    return raw.getvalue()


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    source = build_archive()
    checksum = f"{sha256(source).hexdigest()}  {ARCHIVE.name}\n"
    if options.check:
        assert ARCHIVE.read_bytes() == source, "Standalone archive differs from package source"
        assert CHECKSUM.read_text() == checksum, "Standalone archive checksum differs"
    else:
        ARCHIVE.write_bytes(source)
        CHECKSUM.write_text(checksum)
    print("Standalone archive and checksum agree.")
