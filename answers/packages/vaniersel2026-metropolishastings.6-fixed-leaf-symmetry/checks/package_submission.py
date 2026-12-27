"""Build or verify a deterministic standalone Palomar source archive."""

import argparse
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tarfile import TarInfo, open as tar_open

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "vaniersel2026-metropolishastings.6-fixed-leaf-symmetry"
ARCHIVE = ROOT / "submission" / "palomar-submission.tar.gz"
CHECKSUM = ARCHIVE.parent / "SHA256SUMS"


def material():
    files = [ROOT / "LICENSE", *ROOT.glob("*.md"), *ROOT.glob("*.py")]
    for name in ("lean", "docs", "checks"):
        files.extend(path for path in (ROOT / name).rglob("*")
                     if path.is_file() and not ({".lake", "__pycache__"} & set(path.parts)))
    return {f"{PACKAGE}/{path.relative_to(ROOT).as_posix()}": path.read_bytes()
            for path in sorted(files)}


def digest():
    return f"{sha256(ARCHIVE.read_bytes()).hexdigest()}  {ARCHIVE.name}\n"


def build(content):
    ARCHIVE.parent.mkdir(parents=True, exist_ok=True)
    with ARCHIVE.open("wb") as stream, GzipFile(fileobj=stream, mode="wb", filename="", mtime=0) as gz:
        with tar_open(fileobj=gz, mode="w") as bundle:
            for name, data in content.items():
                member = TarInfo(name)
                member.mode = 0o644
                member.size = len(data)
                bundle.addfile(member, BytesIO(data))
    CHECKSUM.write_text(digest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    content = material()
    if not opts.check:
        build(content)
    assert CHECKSUM.read_text() == digest()
    with tar_open(ARCHIVE) as bundle:
        assert bundle.getnames() == list(content)
        for entry in bundle:
            assert entry.isfile() and bundle.extractfile(entry).read() == content[entry.name]
    print("Source archive and checksum match the package.")


if __name__ == "__main__":
    main()
