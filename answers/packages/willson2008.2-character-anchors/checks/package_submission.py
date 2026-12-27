"""Build or verify a deterministic source archive."""

from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tarfile import TarInfo, open as tar_open


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission" / "palomar-submission.tar.gz"
PREFIX = "willson2008.2-character-anchors"


def expected():
    files = [ROOT / p for p in ("LICENSE", "README.md", "SOURCE_AUDIT.md", "VERIFICATION.md")]
    for name in ("lean", "docs", "checks"):
        files.extend(path for path in (ROOT / name).rglob("*")
                     if path.is_file() and not {".git", ".lake", "__pycache__"}.intersection(path.parts))
    return {f"{PREFIX}/{p.relative_to(ROOT).as_posix()}": p.read_bytes() for p in sorted(files)}


def checksum(path):
    return f"{sha256(path.read_bytes()).hexdigest()}  {path.name}\n"


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("wb") as stream, GzipFile(fileobj=stream, mode="wb", filename="", mtime=0) as output:
        with tar_open(fileobj=output, mode="w") as bundle:
            for name, content in data.items():
                member = TarInfo(name)
                member.mode = 0o644
                member.size = len(content)
                bundle.addfile(member, BytesIO(content))
    path.with_name("SHA256SUMS").write_text(checksum(path))


def check(path, data):
    with tar_open(path) as bundle:
        if bundle.getnames() != list(data):
            raise SystemExit("Archive and source paths differ.")
        for name, content in data.items():
            if bundle.extractfile(name).read() != content:
                raise SystemExit(f"Archive differs at {name}")
    if path.with_name("SHA256SUMS").read_text() != checksum(path):
        raise SystemExit("Archive checksum mismatch.")
    print(checksum(path), end="")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without writing")
    args = parser.parse_args()
    sources = expected()
    if not args.check:
        write(ARCHIVE, sources)
    check(ARCHIVE, sources)
