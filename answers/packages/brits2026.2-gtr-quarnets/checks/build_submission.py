"""Build or verify deterministic Lean source and complete package archives."""
import argparse
import gzip
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import tarfile
import zipfile


ROOT = Path(__file__).resolve().parents[1]
SOURCE = "GTRQuarnets-source.tar.gz"
BUNDLE = "submission.zip"
MANIFEST = "MANIFEST.json"
DIGEST = BUNDLE + ".sha256"
SKIP = {".git", ".lake", "__pycache__", "rendered", "tmp"}
AUXILIARY = {".pyc", ".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz"}


def payload(root):
    files = {}
    for name in ("LICENSE", "README.md", "SUBMISSION.md"):
        files[name] = (root / name).read_bytes()
    for directory in ("lean", "checks", "src", "docs"):
        for path in (root / directory).rglob("*"):
            key = path.relative_to(root)
            if path.is_file() and not SKIP.intersection(key.parts) and key.suffix not in AUXILIARY:
                files[key.as_posix()] = path.read_bytes()
    for key in ("docs/paper.pdf", "docs/paper.tex", "docs/FORMALIZATION.md", "docs/VERIFICATION.md",
                "checks/comparator.py", "lean/palomar/GTRQuarnets/comparator.json"):
        if not files.get(key):
            raise SystemExit(f"Missing deliverable {key}")
    return files


def source(files):
    stream = BytesIO()
    with gzip.GzipFile(filename="", fileobj=stream, mode="wb", mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w") as archive:
            for name in sorted(files):
                data = files[name]
                item = tarfile.TarInfo("GTRQuarnets/" + name)
                item.mode, item.size = 0o644, len(data)
                archive.addfile(item, BytesIO(data))
    return stream.getvalue()


def build(root=ROOT):
    files = payload(root)
    files[SOURCE] = source(files)
    metadata = {
        "format": 1,
        "verification": "See docs/VERIFICATION.md for local build, replay and exact arithmetic checks.",
        "files": [
            {"path": name, "bytes": len(data), "sha256": sha256(data).hexdigest()}
            for name, data in sorted(files.items())
        ],
    }
    files[MANIFEST] = (json.dumps(metadata, indent=2) + "\n").encode()
    output = BytesIO()
    with zipfile.ZipFile(output, "w") as archive:
        for name, data in sorted(files.items()):
            item = zipfile.ZipInfo(name)
            item.external_attr = 0o100644 << 16
            archive.writestr(item, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    data = output.getvalue()
    digest = (sha256(data).hexdigest() + "  " + BUNDLE + "\n").encode()
    return {SOURCE: files[SOURCE], MANIFEST: files[MANIFEST], BUNDLE: data, DIGEST: digest}


def verify(root=ROOT, destination=ROOT):
    files = payload(root)
    with tarfile.open(destination / SOURCE) as archive:
        if archive.getnames() != ["GTRQuarnets/" + name for name in sorted(files)]:
            raise SystemExit("Source paths differ")
        for name, data in files.items():
            if archive.extractfile("GTRQuarnets/" + name).read() != data:
                raise SystemExit(f"Source archive differs at {name}")
    files[SOURCE] = (destination / SOURCE).read_bytes()
    files[MANIFEST] = (destination / MANIFEST).read_bytes()
    records = json.loads(files[MANIFEST])["files"]
    if records != [{"path": name, "bytes": len(data), "sha256": sha256(data).hexdigest()}
                   for name, data in sorted(files.items()) if name != MANIFEST]:
        raise SystemExit("Manifest differs")
    with zipfile.ZipFile(destination / BUNDLE) as archive:
        if archive.namelist() != sorted(files):
            raise SystemExit("Bundle paths differ")
        for name, data in files.items():
            if archive.read(name) != data:
                raise SystemExit(f"Bundle differs at {name}")
    digest = sha256((destination / BUNDLE).read_bytes()).hexdigest()
    if (destination / DIGEST).read_text() != digest + "  " + BUNDLE + "\n":
        raise SystemExit("Digest mismatch")
    print("Verified source, manifest and package archive", digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify existing archives")
    parser.add_argument("--destination", type=Path, default=ROOT)
    args = parser.parse_args()
    if not args.check:
        args.destination.mkdir(parents=True, exist_ok=True)
        for name, data in build().items():
            (args.destination / name).write_bytes(data)
    verify(destination=args.destination)
