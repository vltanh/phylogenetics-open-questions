"""Create and verify the deterministic source archive, excluding build and cache files."""
from hashlib import sha256
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "jiang2001.1-weighted-local-cleaning.zip"
RECEIPT = ROOT / "checks/archive-verification.json"
EXCLUDED = {".lake", ".git", "__pycache__"}
files = sorted(
    (p for p in ROOT.rglob("*")
    if p.is_file() and not (EXCLUDED & set(p.relative_to(ROOT).parts))
    and p not in {ARCHIVE, RECEIPT} and p.suffix != ".pyc"),
    key=lambda p: p.relative_to(ROOT).as_posix(),
)
with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as output:
    for path in files:
        name = ROOT.name + "/" + str(path.relative_to(ROOT))
        item = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
        item.create_system = 3
        item.external_attr = 0o100644 << 16
        item.compress_type = zipfile.ZIP_DEFLATED
        output.writestr(item, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
with zipfile.ZipFile(ARCHIVE) as archive:
    names = archive.namelist()
    assert len(names) == len(files) == len(set(names))
    assert names == sorted(names)
    for path, name in zip(files, names):
        assert archive.read(name) == path.read_bytes(), name
        assert archive.getinfo(name).date_time == (1980, 1, 1, 0, 0, 0)
receipt = {
    "archive": ARCHIVE.name,
    "sha256": sha256(ARCHIVE.read_bytes()).hexdigest(),
    "bytes": ARCHIVE.stat().st_size,
    "members": len(files),
    "all_members_byte_verified": True,
    "timestamp": "1980-01-01T00:00:00",
    "excluded": ["build/dependency caches", "Python bytecode", ARCHIVE.name, "checks/archive-verification.json"],
}
RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))
