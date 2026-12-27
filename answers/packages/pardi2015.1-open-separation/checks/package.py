"""Create or verify the pinned source archive without running Lean."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
files = [root / "LICENSE", *root.glob("*.md"), *root.glob("*.py")]
for folder in ("checks", "docs", "lean"):
    files.extend(p for p in (root / folder).rglob("*")
                 if p.is_file() and not {".lake", "__pycache__"}.intersection(p.parts))
buffer = BytesIO()
with ZipFile(buffer, "w") as archive:
    for path in sorted(files):
        if path.suffix == ".log":
            continue
        info = ZipInfo(path.relative_to(root).as_posix(), (1980, 1, 1, 0, 0, 0))
        info.compress_type = ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, path.read_bytes())
payload = buffer.getvalue()
target = root / "submission/palomar-source.zip"
checksum = root / "submission/SHA256SUMS"
digest = f"{sha256(payload).hexdigest()}  palomar-source.zip\n"
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
if parser.parse_args().write:
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(payload)
    checksum.write_text(digest)
elif target.read_bytes() != payload or checksum.read_text() != digest:
    raise SystemExit("standalone source archive differs from its inputs")
print(digest, end="")
