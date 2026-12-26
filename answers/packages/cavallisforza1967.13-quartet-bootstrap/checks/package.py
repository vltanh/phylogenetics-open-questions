"""Rebuild the standalone source archive from the question package."""
from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

parser = ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
files = [root / "README.md", *sorted((root / "checks").glob("*.py")),
         *sorted((root / "checks").glob("*.json")), root / "docs/sources.md", *sorted((root / "docs").glob("paper.*"))]
files.extend(path for path in sorted((root / "lean").rglob("*"))
             if path.is_file() and ".lake" not in path.parts)
target = root / "palomar-source.zip"
checksum = root / "palomar-source.zip.sha256"
buffer = BytesIO()
with ZipFile(buffer, "w") as archive:
    for file in sorted(files):
        entry = ZipInfo(file.relative_to(root).as_posix(), (2000, 1, 1, 0, 0, 0))
        entry.external_attr = 0o100644 << 16
        archive.writestr(entry, file.read_bytes(), compress_type=ZIP_DEFLATED)

data = buffer.getvalue()
digest = f"{sha256(data).hexdigest()}  {target.name}\n"
if args.check:
    if data != target.read_bytes() or digest != checksum.read_text():
        raise SystemExit("Archive or checksum differs from the source package")
else:
    target.write_bytes(data)
    checksum.write_text(digest)
