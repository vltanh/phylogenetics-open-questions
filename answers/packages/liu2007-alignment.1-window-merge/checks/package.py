#!/usr/bin/env python3
"""Build or check the reproducible standalone source archive."""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "submission"
ARCHIVE = OUTPUT / "liu2007-alignment.1-window-merge-palomar.zip"
MANIFEST = OUTPUT / "manifest.json"
CHECKSUM = OUTPUT / "SHA256SUMS"
STAMP = (2026, 12, 3, 0, 0, 0)


def source_files():
    ignored = {"submission", "__pycache__", ".lake"}
    generated = {".aux", ".log", ".out", ".pyc", ".olean", ".ilean"}
    return sorted(
        path for path in ROOT.rglob("*")
        if path.is_file()
        and not ignored.intersection(path.relative_to(ROOT).parts)
        and path.suffix not in generated
    )


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def entry_name(path):
    return f"{ROOT.name}/{path.relative_to(ROOT)}"


def check_archive(sources, expected):
    assert json.loads(MANIFEST.read_text()) == expected, "manifest is stale"
    with zipfile.ZipFile(ARCHIVE) as bundle:
        names = {entry_name(path) for path in [*sources, MANIFEST]}
        assert set(bundle.namelist()) == names, "archive file set differs"
        for path in [*sources, MANIFEST]:
            assert bundle.read(entry_name(path)) == path.read_bytes(), path
    assert CHECKSUM.read_text() == f"{digest(ARCHIVE)}  {ARCHIVE.name}\n"


def build_archive(sources, expected):
    OUTPUT.mkdir(exist_ok=True)
    MANIFEST.write_text(json.dumps(expected, indent=2, sort_keys=True) + "\n")
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as bundle:
        for path in [*sources, MANIFEST]:
            entry = zipfile.ZipInfo(entry_name(path), STAMP)
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            bundle.writestr(entry, path.read_bytes())
    CHECKSUM.write_text(f"{digest(ARCHIVE)}  {ARCHIVE.name}\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    sources = source_files()
    expected = {
        "format": 1,
        "question": "liu2007-alignment.1",
        "files": {str(path.relative_to(ROOT)): digest(path) for path in sources},
    }
    if args.check:
        check_archive(sources, expected)
    else:
        build_archive(sources, expected)
    print(json.dumps({"archive": ARCHIVE.name, "files": len(sources) + 1,
                      "sha256": digest(ARCHIVE)}))


if __name__ == "__main__":
    main()
