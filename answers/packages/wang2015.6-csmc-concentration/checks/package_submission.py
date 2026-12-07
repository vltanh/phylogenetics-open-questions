"""Create and verify the standalone CSMC source archive."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
archive = root / "palomar-submission.zip"
files = [root / "README.md"]
for folder in ("lean", "docs", "checks"):
    files.extend(
        path for path in (root / folder).rglob("*")
        if path.is_file() and not ({".lake", "__pycache__"} & set(path.parts))
    )

content = {f"{root.name}/{path.relative_to(root)}": path.read_bytes() for path in files}
content[f"{root.name}/LICENSE"] = (root / "lean/LICENSE").read_bytes()
with ZipFile(archive, "w") as bundle:
    for name, data in sorted(content.items()):
        entry = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
        entry.create_system = 3
        entry.external_attr = 0o100644 << 16
        bundle.writestr(entry, data)
with ZipFile(archive) as bundle:
    assert set(bundle.namelist()) == content.keys()
    assert all(bundle.read(name) == data for name, data in content.items())
checksum = sha256(archive.read_bytes()).hexdigest()
archive.with_suffix(".zip.sha256").write_text(f"{checksum}  {archive.name}\n")
