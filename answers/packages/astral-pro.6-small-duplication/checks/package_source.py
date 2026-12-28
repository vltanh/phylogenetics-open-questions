"""Build the standalone Palomar source zip reproducibly."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


root = Path(__file__).resolve().parents[1]
source = [root / name for name in (".gitignore", "LICENSE", "LEAN.md", "README.md")]
for folder in ("checks", "docs", "lean"):
    source.extend(
        path for path in (root / folder).rglob("*")
        if path.is_file() and not ({".lake", "__pycache__"} & set(path.relative_to(root).parts))
    )
files = {path.relative_to(root).as_posix(): path.read_bytes() for path in source}
files["SHA256SUMS"] = "".join(
    f"{sha256(content).hexdigest()}  {name}\n" for name, content in sorted(files.items())
).encode()
archive = root / "palomar-source.zip"
with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as bundle:
    for name, content in sorted(files.items()):
        entry = ZipInfo(f"SmallDuplication-source/{name}", date_time=(2026, 12, 4, 0, 0, 0))
        entry.compress_type = ZIP_DEFLATED
        entry.create_system = 3
        entry.external_attr = 0o100644 << 16
        bundle.writestr(entry, content, compresslevel=9)
with ZipFile(archive) as bundle:
    assert bundle.testzip() is None
    assert set(bundle.namelist()) == {f"SmallDuplication-source/{name}" for name in files}
    for name, content in files.items():
        assert bundle.read(f"SmallDuplication-source/{name}") == content
(root / "palomar-source.zip.sha256").write_text(f"{sha256(archive.read_bytes()).hexdigest()}  {archive.name}\n")
print(f"Checked {len(files)} archive members byte for byte")
