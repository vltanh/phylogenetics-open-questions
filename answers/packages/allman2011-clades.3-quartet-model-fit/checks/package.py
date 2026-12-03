"""Write or verify the deterministic standalone Lean and manuscript archive."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
source_files = [
    ROOT / "README.md", ROOT / "docs/paper.tex", ROOT / "docs/paper.pdf",
    ROOT / "docs/theorem-map.tsv", ROOT / "checks/example.json",
]
source_files.extend(
    p for p in (ROOT / "lean").rglob("*")
    if p.is_file() and ".lake" not in p.relative_to(ROOT).parts
)
source_files.extend(sorted((ROOT / "checks").glob("*.py")))

buffer = BytesIO()
with ZipFile(buffer, "w") as archive:
    for path in sorted(source_files):
        info = ZipInfo(path.relative_to(ROOT).as_posix(), (2026, 12, 3, 0, 0, 0))
        info.compress_type = ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, path.read_bytes())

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
    raise SystemExit("archive and checksum do not match the standalone sources")
print(f"Verified source archive with {len(source_files)} files and SHA-256 {sha256(payload).hexdigest()}.")
