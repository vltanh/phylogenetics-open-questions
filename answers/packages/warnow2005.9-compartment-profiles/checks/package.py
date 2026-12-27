"""Package the standalone Lean source and verify each archive member."""

import argparse
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ARCHIVE = ROOT / "palomar-source.zip"


def expected():
    return {p.relative_to(LEAN).as_posix(): p.read_bytes() for p in sorted(LEAN.rglob("*"))
            if p.is_file() and not {".lake", ".git", "__pycache__"}.intersection(p.parts)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true")
    opts = parser.parse_args()
    data = expected()
    if opts.build:
        with ZipFile(ARCHIVE, "w") as archive:
            for name, value in data.items():
                entry = ZipInfo(name)
                entry.external_attr = 0o100644 << 16
                archive.writestr(entry, value, compress_type=ZIP_DEFLATED)
    with ZipFile(ARCHIVE) as archive:
        assert archive.namelist() == list(data)
        for entry in archive.infolist():
            assert archive.read(entry) == data[entry.filename]
    print(sha256(ARCHIVE.read_bytes()).hexdigest(), ARCHIVE.name)


if __name__ == "__main__":
    main()
