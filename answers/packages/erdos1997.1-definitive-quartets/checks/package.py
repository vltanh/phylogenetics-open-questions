"""Build the standalone ZIP and package checksum manifest."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
lean = root / "lean" if (root / "lean/lakefile.toml").is_file() else root
entries = {name: lean / name for name in ("LICENSE", "lakefile.toml", "lake-manifest.json",
                                          "lean-toolchain")}
entries.update({name: root / name for name in ("README.md", "RESEARCH.md")})
for base, dirs in ((lean, ("DefinitiveQuartets", "palomar", "scripts")),
                   (root, ("checks", "docs"))):
    for directory in dirs:
        for path in (base / directory).rglob("*"):
            relative = path.relative_to(base)
            if path.is_file() and not {".lake", "__pycache__"}.intersection(relative.parts):
                entries[relative.as_posix()] = path

archive_path = root / "submission.zip"
with ZipFile(archive_path, "w") as archive:
    for name, path in sorted(entries.items()):
        entry = ZipInfo(name)
        entry.compress_type = ZIP_DEFLATED
        entry.external_attr = 0o100644 << 16
        archive.writestr(entry, path.read_bytes())

with ZipFile(archive_path) as archive:
    assert set(entries) == set(archive.namelist())
    for name, path in entries.items():
        assert archive.read(name) == path.read_bytes()

digest_path = root / "submission.zip.sha256"
digest_path.write_text(f"{sha256(archive_path.read_bytes()).hexdigest()}  {archive_path.name}\n")
if lean != root:
    files = set(entries.values()) | {root / "LICENSE", archive_path, digest_path}
    (root / "MANIFEST.sha256").write_text("".join(
        f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(root).as_posix()}\n"
        for path in sorted(files)
    ))
print(digest_path.read_text().strip())
