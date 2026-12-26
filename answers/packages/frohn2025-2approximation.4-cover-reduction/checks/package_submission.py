"""Create and byte-check the standalone source archive."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
archive = root / "palomar-source.zip"
excluded = {".lake", "__pycache__"}
files = [root / name for name in ("README.md", "reduction.py", "orchard.py", "verify.py", "verify_repair.py", "verify_orchard.py", "SCOPE.md")]
for folder in ("lean", "docs", "checks"):
    files.extend(path for path in (root / folder).rglob("*")
                 if path.is_file() and not (set(path.relative_to(root).parts) & excluded))

content = {str(path.relative_to(root)): path.read_bytes() for path in files}
with ZipFile(archive, "w") as bundle:
    for path, data in sorted(content.items()):
        member = ZipInfo(path)
        member.create_system = 3
        member.external_attr = 0o100644 << 16
        bundle.writestr(member, data, compress_type=ZIP_DEFLATED, compresslevel=9)

with ZipFile(archive) as bundle:
    assert set(bundle.namelist()) == set(content)
    for path, data in content.items():
        assert bundle.read(path) == data

checksum = sha256(archive.read_bytes()).hexdigest()
archive.with_suffix(".zip.sha256").write_text(f"{checksum}  {archive.name}\n")
