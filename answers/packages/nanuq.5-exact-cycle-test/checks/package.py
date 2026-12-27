"""Build or verify the reproducible archive of manuscript, checks and Lean sources."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
SKIP = {".git", ".lake", "__pycache__"}
AUX = {".pyc", ".aux", ".fls", ".log", ".out", ".olean", ".ilean", ".trace", ".synctex.gz"}


def sources():
    for name in (".gitignore", "LICENSE", "LEAN.md", "README.md", "cycle_test.py", "certificate.py",
                 "nanuq32.py", "NANUQ32.R"):
        yield ROOT / name
    for directory in ("docs", "checks", "lean"):
        for path in (ROOT / directory).rglob("*"):
            if SKIP.intersection(path.relative_to(ROOT).parts) or not path.is_file():
                continue
            if path.suffix not in AUX and not path.name.endswith(".synctex.gz"):
                yield path


def bundle():
    paths = sorted(sources())
    for key in ("docs/paper.pdf", "docs/paper.tex", "docs/FORMALIZATION.md", "docs/theorem-map.tsv",
                "checks/verify.py", "checks/catalogue.py", "checks/palomar-v0.4.schema.json",
                "lean/palomar/ExactCycleTest/comparator.json",
                "lean/palomar/ExactCycleTest/formalization.yaml"):
        if ROOT / key not in paths or not (ROOT / key).stat().st_size:
            raise SystemExit(f"Missing deliverable {key}")
    buffer = BytesIO()
    with ZipFile(buffer, "w") as archive:
        for path in paths:
            record = ZipInfo(path.relative_to(ROOT).as_posix(), (2026, 12, 3, 0, 0, 0))
            record.compress_type = ZIP_DEFLATED
            record.create_system = 3
            record.external_attr = 0o100644 << 16
            archive.writestr(record, path.read_bytes())
    return buffer.getvalue()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--destination", type=Path, default=ROOT)
    args = parser.parse_args()
    target = args.destination / "palomar-source.zip"
    checksum = args.destination / "palomar-source.zip.sha256"
    payload = bundle()
    digest = f"{sha256(payload).hexdigest()}  {target.name}\n"
    if args.write:
        args.destination.mkdir(parents=True, exist_ok=True)
        target.write_bytes(payload)
        checksum.write_text(digest)
    if payload != target.read_bytes() or digest != checksum.read_text():
        raise SystemExit("Archive or checksum differs from the standalone sources.")
    print("Archive and sources agree.")
