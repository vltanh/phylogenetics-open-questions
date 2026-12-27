"""Build or verify the reproducible standalone archive."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-submission.zip"
CHECKSUM = ROOT / "palomar-submission.zip.sha256"

paths = [ROOT / "README.md"]
for directory in ("lean", "checks", "docs"):
    paths.extend(path for path in (ROOT / directory).rglob("*")
                 if path.is_file() and not {".lake", "__pycache__"}.intersection(path.relative_to(ROOT).parts))

buffer = BytesIO()
with ZipFile(buffer, "w") as archive:
    for path in sorted(paths):
        entry = ZipInfo(path.relative_to(ROOT).as_posix(), (2026, 12, 3, 0, 0, 0))
        entry.compress_type = ZIP_DEFLATED
        entry.external_attr = 0o100644 << 16
        archive.writestr(entry, path.read_bytes())

parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
payload = buffer.getvalue()
digest = sha256(payload).hexdigest()
checksum = f"{digest}  {ARCHIVE.name}\n"
if parser.parse_args().write:
    ARCHIVE.write_bytes(payload)
    CHECKSUM.write_text(checksum)
elif ARCHIVE.read_bytes() != payload or CHECKSUM.read_text() != checksum:
    raise SystemExit("standalone archive or checksum differs from the checkout")
print(f"Verified standalone archive SHA-256 {digest}")
