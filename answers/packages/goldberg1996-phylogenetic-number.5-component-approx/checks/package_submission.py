"""Create or verify the deterministic standalone source archive."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
lean = root / "lean" if (root / "lean").is_dir() else root
sources = {
    path.relative_to(root).as_posix(): path
    for path in [root / "README.md", root / "RESEARCH.md",
                 *(root / "docs").glob("*"), *(root / "checks").glob("*.py")]
}
for path in [lean / "LICENSE", lean / "lakefile.toml", lean / "lake-manifest.json",
             lean / "lean-toolchain", *(lean / "ComponentApprox").glob("*.lean"),
             *(lean / "palomar" / "ComponentApprox").glob("*"), *(lean / "scripts").glob("*.lean")]:
    sources[path.relative_to(lean).as_posix()] = path

buffer = BytesIO()
with ZipFile(buffer, "w") as archive:
    for name, path in sorted(sources.items()):
        entry = ZipInfo(name)
        entry.compress_type = ZIP_DEFLATED
        entry.external_attr = 0o100644 << 16
        archive.writestr(entry, path.read_bytes())

target = root / "submission.zip"
checksum = root / "submission.zip.sha256"
payload = buffer.getvalue()
digest = f"{sha256(payload).hexdigest()}  {target.name}\n"
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
if parser.parse_args().write:
    target.write_bytes(payload)
    checksum.write_text(digest)
elif target.read_bytes() != payload or checksum.read_text() != digest:
    raise SystemExit("archive or checksum differs from standalone sources")

with ZipFile(target) as archive:
    assert set(archive.namelist()) == set(sources)
    for name, path in sources.items():
        assert archive.read(name) == path.read_bytes()
