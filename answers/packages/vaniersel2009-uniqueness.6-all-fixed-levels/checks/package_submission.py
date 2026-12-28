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
    for name in (".gitignore", "LICENSE", "PALOMAR.md", "PALOMAR_SUBMISSION.json", "README.md"):
        yield ROOT / name
    for directory in ("algorithms", "docs", "checks", "lean"):
        for path in (ROOT / directory).rglob("*"):
            if SKIP.intersection(path.relative_to(ROOT).parts) or not path.is_file():
                continue
            if path.suffix not in AUX and not path.name.endswith(".synctex.gz"):
                yield path


def bundle():
    paths = sorted(sources())
    for key in ("docs/paper.pdf", "docs/paper.tex", "docs/paper_routes.tsv", "docs/FORMALIZATION.md", "docs/theorem-map.tsv",
                "checks/check.py", "algorithms/transfer.py", "checks/comparator.py", "checks/audit_package.py",
                "checks/sync_palomar.py", "checks/check_routes.py", "checks/palomar-v0.4.schema.json",
                "lean/scripts/targets.json", "lean/palomar/AllLevelsAPX/comparator.json",
                "lean/palomar/AllLevelsAPX/formalization.yaml"):
        if ROOT / key not in paths or not (ROOT / key).stat().st_size:
            raise SystemExit(f"Missing deliverable {key}")
    entries = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in paths}
    manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name, data in entries.items())
    entries["MANIFEST.sha256"] = manifest.encode()
    buffer = BytesIO()
    with ZipFile(buffer, "w") as archive:
        for name, data in sorted(entries.items()):
            record = ZipInfo(name, (2026, 12, 27, 0, 0, 0))
            record.compress_type = ZIP_DEFLATED
            record.create_system = 3
            record.external_attr = 0o100644 << 16
            archive.writestr(record, data)
    return buffer.getvalue(), manifest


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="build and verify the bundle")
    mode.add_argument("--check", action="store_true", help="verify the existing bundle (default)")
    parser.add_argument("--destination", type=Path, default=ROOT)
    args = parser.parse_args()
    target = args.destination / "palomar-source.zip"
    checksum = args.destination / "palomar-source.zip.sha256"
    inventory = args.destination / "MANIFEST.sha256"
    payload, manifest = bundle()
    digest = f"{sha256(payload).hexdigest()}  {target.name}\n"
    if args.write:
        args.destination.mkdir(parents=True, exist_ok=True)
        inventory.write_text(manifest)
        target.write_bytes(payload)
        checksum.write_text(digest)
    if inventory.read_text() != manifest:
        raise SystemExit("Manifest differs from the standalone sources.")
    if payload != target.read_bytes() or digest != checksum.read_text():
        raise SystemExit("Archive or checksum differs from the standalone sources.")
    print("Archive and sources agree.")
