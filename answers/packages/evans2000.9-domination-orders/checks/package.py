"""Reproduce the standalone Lean source and executable check archive."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from subprocess import run
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ("LICENSE", "README.md", "checks", "docs", "lean")
EXCLUDE = {".lake", "__pycache__"}


def archive():
    files = []
    for item in SOURCES:
        path = ROOT / item
        candidates = path.rglob("*") if path.is_dir() else (path,)
        files.extend(p for p in candidates if p.is_file() and not EXCLUDE.intersection(p.relative_to(ROOT).parts))
    data = BytesIO()
    with ZipFile(data, "w", compression=ZIP_DEFLATED, compresslevel=9) as bundle:
        for path in sorted(files):
            info = ZipInfo(path.relative_to(ROOT).as_posix())
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            bundle.writestr(info, path.read_bytes(), compresslevel=9)
    return data.getvalue()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    run([sys.executable, "-B", str(ROOT / "checks/sync_palomar.py")], check=True)
    run([sys.executable, "-B", str(ROOT / "checks/sync_kernel.py")], check=True)
    data = archive()
    zip_path = ROOT / "palomar-source.zip"
    checksum_path = ROOT / "palomar-source.zip.sha256"
    checksum = f"{sha256(data).hexdigest()}  {zip_path.name}\n"
    if args.check:
        if zip_path.read_bytes() != data or checksum_path.read_text() != checksum:
            raise SystemExit("source archive differs from the package")
    else:
        zip_path.write_bytes(data)
        checksum_path.write_text(checksum)
    print(checksum, end="")


if __name__ == "__main__":
    main()
