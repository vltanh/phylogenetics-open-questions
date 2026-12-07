"""Build or check the reproducible standalone archive."""

from argparse import ArgumentParser
import gzip
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission/palomar-source.tar.gz"
CHECKSUM = ROOT / "submission/palomar-source.tar.gz.sha256"

sources = [ROOT / "README.md", ROOT / "RESEARCH.md", ROOT / "submission/README.md"]
for base in ("lean", "checks", "docs"):
    sources.extend(
        source for source in (ROOT / base).rglob("*")
        if source.is_file() and not {".lake", "__pycache__"}.intersection(source.relative_to(ROOT).parts)
    )

raw = BytesIO()
with gzip.GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as stream:
    with tarfile.open(fileobj=stream, mode="w") as archive:
        for path in sorted(sources):
            content = path.read_bytes()
            member = tarfile.TarInfo(path.relative_to(ROOT).as_posix())
            member.size = len(content)
            member.mode = 0o644
            archive.addfile(member, BytesIO(content))

parser = ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group(required=True)
mode.add_argument("--write", action="store_true")
mode.add_argument("--check", action="store_true")
options = parser.parse_args()
payload = raw.getvalue()
checksum = f"{sha256(payload).hexdigest()}  {ARCHIVE.name}\n"
if options.write:
    ARCHIVE.write_bytes(payload)
    CHECKSUM.write_text(checksum)
elif ARCHIVE.read_bytes() != payload or CHECKSUM.read_text() != checksum:
    raise SystemExit("standalone archive or checksum differs from the source")
print(f"Verified standalone archive SHA-256 {sha256(payload).hexdigest()}")
