"""Build or verify the deterministic standalone source archive."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
import json
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from sync_palomar import LEAN, ROOT, MODULE, sync


ARCHIVE = ROOT / "submission" / "palomar-source.zip"
CHECKSUM = ARCHIVE.with_suffix(".sha256")


def verify_sources():
    sync(check=True)
    checked = list((LEAN / MODULE).glob("*.lean"))
    checked.append(LEAN / "palomar" / MODULE / "Solution.lean")
    assert all(not re.search(r"\b(sorry|admit)\b", path.read_text()) for path in checked)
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
    with ZipFile(raw, "w") as archive:
        for name, path in sorted(inputs.items()):
            entry = ZipInfo(name)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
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
