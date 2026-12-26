"""Rebuild the standalone source archive from the question package."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
files = [root / "README.md", *sorted((root / "checks").glob("*.py")),
         root / "checks/results.json", *sorted((root / "docs").glob("paper.*"))]
files.extend(path for path in sorted((root / "lean").rglob("*"))
             if path.is_file() and ".lake" not in path.parts)
with ZipFile(root / "palomar-source.zip", "w") as archive:
    for file in files:
        entry = ZipInfo(file.relative_to(root).as_posix(), (2000, 1, 1, 0, 0, 0))
        entry.external_attr = 0o100644 << 16
        archive.writestr(entry, file.read_bytes(), compress_type=ZIP_DEFLATED)
