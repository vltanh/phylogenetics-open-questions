"""Write or verify a deterministic standalone archive of the source package."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
source_paths = [ROOT / "README.md", ROOT / "VERIFICATION.md"]
source_paths.extend((ROOT / "src").glob("*.py"))
source_paths.extend((ROOT / "checks").glob("*.json"))
source_paths.extend((ROOT / "docs").glob("*"))
source_paths.extend((ROOT / "checks").glob("*.py"))
source_paths.extend(path for path in (ROOT / "lean").rglob("*")
                    if path.is_file() and ".lake" not in path.relative_to(ROOT).parts)
buffer = BytesIO()
with ZipFile(buffer, "w") as archive:
    for path in sorted(source_paths):
        record = ZipInfo(path.relative_to(ROOT).as_posix(), (2026, 12, 3, 0, 0, 0))
        record.compress_type = ZIP_DEFLATED
        record.external_attr = 0o100644 << 16
        archive.writestr(record, path.read_bytes())

payload = buffer.getvalue()
digest = f"{sha256(payload).hexdigest()}  palomar-source.zip\n"
target = ROOT / "submission/palomar-source.zip"
checksum = ROOT / "submission/palomar-source.sha256"
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
if parser.parse_args().write:
    target.write_bytes(payload)
    checksum.write_text(digest)
elif payload != target.read_bytes() or digest != checksum.read_text():
    raise SystemExit("archive or checksum differs from the standalone sources")
print(f"Source archive verified with SHA-256 {digest.split()[0]}.")
