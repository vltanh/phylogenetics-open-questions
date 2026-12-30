"""Build or check the deterministic source and manuscript archive."""

import argparse
import hashlib
import zipfile
from io import BytesIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "palomar-source.zip"
CHECKSUM = ROOT / "palomar-source.zip.sha256"


def material():
    omitted = {"MANIFEST.sha256", OUTPUT.name, CHECKSUM.name}
    for path in sorted(ROOT.rglob("*")):
        name = path.relative_to(ROOT)
        if {".lake", ".git", "__pycache__", "variants"}.intersection(name.parts):
            continue
        if path.is_file() and name.as_posix() not in omitted:
            yield name.as_posix(), path.read_bytes()


def build():
    buf = BytesIO()
    with zipfile.ZipFile(buf, mode="w") as archive:
        for name, data in material():
            info = zipfile.ZipInfo(name, (2026, 12, 4, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(
                info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9
            )
    return buf.getvalue()


def checksum(data):
    return f"{hashlib.sha256(data).hexdigest()}  {OUTPUT.name}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="compare the archive to the package"
    )
    args = parser.parse_args()
    if not args.check:
        data = build()
        OUTPUT.write_bytes(data)
        CHECKSUM.write_text(checksum(data))
    if CHECKSUM.read_text() != checksum(OUTPUT.read_bytes()):
        raise SystemExit("Archive checksum mismatch")
    with zipfile.ZipFile(OUTPUT) as archive:
        if archive.namelist() != [name for name, _ in material()]:
            raise SystemExit("Archive member list mismatch")
        for name, data in material():
            if archive.read(name) != data:
                raise SystemExit(f"Archive differs at {name}")
    print("PASS source archive and checksum")


if __name__ == "__main__":
    main()
