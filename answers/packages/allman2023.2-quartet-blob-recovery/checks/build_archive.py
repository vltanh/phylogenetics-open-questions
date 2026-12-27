"""Build a deterministic source archive or compare it with the package."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-source.zip"
CHECKSUM = ROOT / "palomar-source.sha256"


def expected():
    paths = [ROOT / p for p in ("LICENSE", "README.md", "RESEARCH_NOTE.md", "VERIFICATION.md")]
    for directory in ("checks", "code", "docs", "lean"):
        paths.extend(p for p in (ROOT / directory).rglob("*") if p.is_file()
                     and not {".lake", ".git", "__pycache__"}.intersection(p.parts))
    return {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(paths)}


def write(data):
    with ZipFile(ARCHIVE, mode="w") as archive:
        for name, content in data.items():
            stamp = ZipInfo(name, (2026, 12, 4, 0, 0, 0))
            stamp.create_system = 3
            stamp.external_attr = 0o100644 << 16
            archive.writestr(stamp, content, compress_type=ZIP_DEFLATED, compresslevel=9)
    CHECKSUM.write_text(f"{sha256(ARCHIVE.read_bytes()).hexdigest()}  {ARCHIVE.name}\n")


def check(data):
    with ZipFile(ARCHIVE) as archive:
        if archive.namelist() != list(data):
            raise SystemExit("Archive members differ from source paths")
        for name, content in data.items():
            if archive.read(name) != content:
                raise SystemExit(f"Archive differs at {name}")
    digest = sha256(ARCHIVE.read_bytes()).hexdigest()
    if CHECKSUM.read_text() != f"{digest}  {ARCHIVE.name}\n":
        raise SystemExit("Archive checksum mismatch")
    print(digest, ARCHIVE.name)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without writing")
    args = parser.parse_args()
    sources = expected()
    if not args.check:
        write(sources)
    check(sources)
