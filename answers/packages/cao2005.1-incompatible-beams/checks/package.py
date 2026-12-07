"""Build or verify the deterministic standalone source archive."""

from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
import json
import re
from tarfile import TarInfo, open as tar_open

from sync_palomar import LEAN, ROOT, MODULE, sync


ARCHIVE = ROOT / "submission" / "palomar-source.tar.gz"
CHECKSUM = ARCHIVE.with_name("palomar-source.sha256")


def verify_sources():
    sync(check=True)
    project_sources = list((LEAN / MODULE).glob("*.lean"))
    project_sources.append(LEAN / "palomar" / MODULE / "Solution.lean")
    assert all(not re.search(r"\b(sorry|admit)\b", path.read_text()) for path in project_sources)
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert all(re.fullmatch(r"[0-9a-f]{40}", pin["rev"]) for pin in manifest["packages"])


def archive_bytes():
    inputs = {name: LEAN / name for name in (
        "LICENSE", "README.md", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    )}
    for base, folders in ((LEAN, (MODULE, "palomar", "scripts")), (ROOT, ("docs", "checks"))):
        for folder in folders:
            for path in (base / folder).rglob("*"):
                relative = path.relative_to(base)
                if path.is_file() and not {".lake", "__pycache__"}.intersection(relative.parts):
                    inputs[relative.as_posix()] = path
    raw = BytesIO()
    with GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as stream:
        with tar_open(fileobj=stream, mode="w") as tar:
            for name, path in sorted(inputs.items()):
                content = path.read_bytes()
                entry = TarInfo(name)
                entry.size = len(content)
                entry.mode = 0o644
                tar.addfile(entry, BytesIO(content))
    return raw.getvalue()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    verify_sources()
    source = archive_bytes()
    digest = f"{sha256(source).hexdigest()}  {ARCHIVE.name}\n"
    if args.check:
        assert ARCHIVE.read_bytes() == source, "standalone archive differs from the checkout"
        assert CHECKSUM.read_text() == digest
    else:
        ARCHIVE.parent.mkdir(exist_ok=True)
        ARCHIVE.write_bytes(source)
        CHECKSUM.write_text(digest)
    print(digest.strip())


if __name__ == "__main__":
    main()
