#!/usr/bin/env python3
"""Deterministic full submission bundle, including hashes of constituent files."""
from pathlib import Path
from hashlib import sha256
from io import BytesIO
import argparse, zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"palomar-submission.zip", "palomar-submission.zip.sha256", "FILES.sha256"}


def files():
    return sorted(p for p in ROOT.rglob("*") if p.is_file() and
                  p.name not in EXCLUDED and not {".lake", ".git", "__pycache__"}.intersection(p.parts) and
                  p.suffix not in {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"})


def build():
    entries = files()
    manifest = "".join(sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(ROOT).as_posix()
                       + "\n" for p in entries).encode()
    payloads = [(p.relative_to(ROOT).as_posix(), p.read_bytes()) for p in entries]
    payloads.append(("FILES.sha256", manifest))
    out = BytesIO()
    with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, content in sorted(payloads):
            item = zipfile.ZipInfo(ROOT.name + "/" + name, date_time=(2026, 11, 29, 0, 0, 0))
            item.compress_type = zipfile.ZIP_DEFLATED
            item.external_attr = 0o100644 << 16
            archive.writestr(item, content)
    return manifest, out.getvalue()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    manifest, archive = build()
    digest = sha256(archive).hexdigest() + "  palomar-submission.zip\n"
    products = {"FILES.sha256": manifest, "palomar-submission.zip": archive,
                "palomar-submission.zip.sha256": digest.encode()}
    if args.check:
        for name, expected in products.items():
            assert (ROOT / name).read_bytes() == expected, name
        print({"reproducible_archive": True, "sha256": digest.split()[0]})
    else:
        for name, content in products.items():
            (ROOT / name).write_bytes(content)
        print({"archive_bytes": len(archive), "sha256": digest.split()[0]})


if __name__ == "__main__":
    main()
