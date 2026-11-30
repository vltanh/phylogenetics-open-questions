"""Create and check the deterministic, source-only Palomar submission bundle."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "SOURCE_MANIFEST.json"
ARCHIVE = ROOT / "palomar-submission.zip"
CHECKSUM = ROOT / "palomar-submission.sha256"
GENERATED = {MANIFEST.name, ARCHIVE.name, CHECKSUM.name}
TEMP_SUFFIXES = {".aux", ".log", ".out", ".toc", ".synctex.gz", ".pyc"}


def source_files():
    return sorted(
        p for p in ROOT.rglob("*")
        if p.is_file()
        and not any(part in {".lake", "__pycache__", ".git"} for part in p.relative_to(ROOT).parts)
        and p.name not in GENERATED
        and p.suffix not in TEMP_SUFFIXES
        and not p.name.endswith(".synctex.gz")
    )


def manifest_data():
    return {
        "format": 1,
        "question": "bordewich2016-reconstructing.3",
        "directory": ROOT.name,
        "formal_verification": "source-reviewed; Lean compilation and kernel checking not run",
        "files": [
            {"path": str(p.relative_to(ROOT)), "bytes": p.stat().st_size,
             "sha256": sha256(p.read_bytes()).hexdigest()}
            for p in source_files()
        ],
    }


def check():
    expected = manifest_data()
    assert json.loads(MANIFEST.read_text()) == expected, "source manifest is stale"
    entries = {ROOT.name + "/" + item["path"]: ROOT / item["path"] for item in expected["files"]}
    entries[ROOT.name + "/" + MANIFEST.name] = MANIFEST
    with zipfile.ZipFile(ARCHIVE) as zf:
        assert zf.namelist() == sorted(entries), "archive file set/order differs"
        for name, path in entries.items():
            assert zf.read(name) == path.read_bytes(), "archive content differs: " + name
            assert zf.getinfo(name).date_time == (2026, 11, 29, 0, 0, 0)
        assert zf.testzip() is None
    actual = sha256(ARCHIVE.read_bytes()).hexdigest()
    assert CHECKSUM.read_text() == f"{actual}  {ARCHIVE.name}\n", "archive checksum differs"
    print(json.dumps({"source_files": len(expected["files"]),
                      "archive_members": len(entries),
                      "archive_bytes": ARCHIVE.stat().st_size,
                      "sha256": actual}, indent=2))


def build():
    MANIFEST.write_text(json.dumps(manifest_data(), indent=2) + "\n")
    paths = sorted(source_files() + [MANIFEST])
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for path in paths:
            entry = zipfile.ZipInfo(ROOT.name + "/" + str(path.relative_to(ROOT)), (2026, 11, 29, 0, 0, 0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            zf.writestr(entry, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    CHECKSUM.write_text(f"{sha256(ARCHIVE.read_bytes()).hexdigest()}  {ARCHIVE.name}\n")
    check()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without rewriting files")
    args = parser.parse_args()
    check() if args.check else build()
