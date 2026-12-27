"""Write or check the source archive and SHA256 manifests."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "bordewich2020.11-marked-splits"
ARCHIVE = ROOT / "submission.zip"
DIGEST = ROOT / "submission.sha256"
MANIFEST = ROOT / "MANIFEST.sha256"


def sources():
    files = [ROOT / "README.md", ROOT / "LICENSE"]
    for directory in ("algorithm", "checks", "docs", "lean"):
        for p in (ROOT / directory).rglob("*"):
            if {".git", ".lake", "__pycache__"} & set(p.relative_to(ROOT).parts):
                continue
            if p.is_file() and p.suffix not in {".pyc", ".log", ".aux", ".out"}:
                files.append(p)
    return {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(files)}


def checksum(content, name):
    return f"{sha256(content).hexdigest()}  {name}\n"


def write(data):
    MANIFEST.write_bytes(data[MANIFEST.name])
    with ZipFile(ARCHIVE, "w", compression=ZIP_DEFLATED) as bundle:
        for name, content in sorted(data.items()):
            member = ZipInfo(f"{PREFIX}/{name}", (1980, 1, 1, 0, 0, 0))
            member.compress_type = ZIP_DEFLATED
            member.external_attr = 0o100644 << 16
            bundle.writestr(member, content, compresslevel=9)
    DIGEST.write_text(checksum(ARCHIVE.read_bytes(), ARCHIVE.name))


def check(data):
    if MANIFEST.read_bytes() != data[MANIFEST.name]:
        raise SystemExit("Source manifest differs.")
    with ZipFile(ARCHIVE) as bundle:
        if bundle.namelist() != [f"{PREFIX}/{name}" for name in sorted(data)]:
            raise SystemExit("Source and archive paths differ.")
        for name, content in data.items():
            if bundle.read(f"{PREFIX}/{name}") != content:
                raise SystemExit(f"Archive differs at {name}")
    digest = checksum(ARCHIVE.read_bytes(), ARCHIVE.name)
    if DIGEST.read_text() != digest:
        raise SystemExit("Archive digest differs.")
    print(digest, end="")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without writing")
    args = parser.parse_args()
    data = sources()
    manifest = "".join(checksum(content, name) for name, content in data.items())
    data[MANIFEST.name] = manifest.encode()
    if not args.check:
        write(data)
    check(data)
