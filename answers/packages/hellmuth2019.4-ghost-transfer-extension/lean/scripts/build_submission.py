"""Deterministic, self-contained single-question review archive."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import zipfile

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "submission"
EXCLUDED = {"submission/palomar-submission.zip", "submission/bundle-manifest.json", "submission/SHA256SUMS"}


def eligible(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and str(rel) not in EXCLUDED and
            not any(part in {".lake", "__pycache__", ".git"} for part in rel.parts) and
            path.suffix not in {".pyc", ".aux", ".log", ".out"})


def products():
    entries = []
    data = io.BytesIO()
    with zipfile.ZipFile(data, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in sorted(p for p in ROOT.rglob("*") if eligible(p)):
            raw = path.read_bytes()
            rel = path.relative_to(ROOT).as_posix()
            entries.append(dict(path=rel, bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest()))
            info = zipfile.ZipInfo(ROOT.name + "/" + rel, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, raw, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    raw_zip = data.getvalue()
    manifest = dict(question="hellmuth2019.4", status="Partial",
                    formal_verification="Lean build, axiom audit and local Comparator passed",
                    archive="palomar-submission.zip", archive_sha256=hashlib.sha256(raw_zip).hexdigest(),
                    files=entries)
    raw_manifest = (json.dumps(manifest, indent=2) + "\n").encode()
    hashes = (hashlib.sha256(raw_zip).hexdigest() + "  palomar-submission.zip\n" +
              hashlib.sha256(raw_manifest).hexdigest() + "  bundle-manifest.json\n").encode()
    return {"palomar-submission.zip": raw_zip, "bundle-manifest.json": raw_manifest, "SHA256SUMS": hashes}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="verify saved products without rewriting")
    args = parser.parse_args()
    expected = products()
    OUT.mkdir(exist_ok=True)
    for name, value in expected.items():
        path = OUT / name
        if args.check:
            assert path.read_bytes() == value, f"Stale submission product: {name}"
        else:
            path.write_bytes(value)
    print(json.dumps(dict(mode="verified" if args.check else "built",
                         files=len(json.loads(expected["bundle-manifest.json"])["files"]),
                         archive_bytes=len(expected["palomar-submission.zip"]),
                         sha256=hashlib.sha256(expected["palomar-submission.zip"]).hexdigest())))


if __name__ == "__main__":
    main()
