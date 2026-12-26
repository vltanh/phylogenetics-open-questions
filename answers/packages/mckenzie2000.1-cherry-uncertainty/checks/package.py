#!/usr/bin/env python3
"""Build or check the deterministic, self-contained draft submission archive."""
from pathlib import Path
from hashlib import sha256
import argparse
import zipfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "checks/MANIFEST.sha256"
ARCHIVE = ROOT / "submission.zip"


def payload():
    files = [ROOT / name for name in ("README.md", "SOURCES.md", "LICENSE", ".gitignore")]
    extensions = {".lean", ".toml", ".json", ".yaml", ".py", ".pdf", ".tex"}
    for directory in ("checks", "docs", "lean"):
        files.extend(p for p in (ROOT / directory).rglob("*")
                     if p.is_file() and p.suffix in extensions
                     and not any(x in p.parts for x in ("__pycache__", ".lake", "tmp")))
    files.append(ROOT / "lean/lean-toolchain")
    return sorted(set(files), key=lambda p: p.relative_to(ROOT).as_posix())


def manifest_text(files):
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n" for p in files)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    files = payload()
    expected = manifest_text(files)
    if args.check:
        assert MANIFEST.read_text() == expected, "Manifest drift"
        with zipfile.ZipFile(ARCHIVE) as archive:
            intended = {f"{ROOT.name}/{f.relative_to(ROOT).as_posix()}": f.read_bytes()
                        for f in files + [MANIFEST]}
            assert len(archive.namelist()) == len(set(archive.namelist()))
            assert set(archive.namelist()) == set(intended)
            for name, data in intended.items():
                assert archive.read(name) == data, name
    else:
        MANIFEST.write_text(expected)
        with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            for file in files + [MANIFEST]:
                info = zipfile.ZipInfo(f"{ROOT.name}/{file.relative_to(ROOT).as_posix()}",
                                       date_time=(2026, 11, 29, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                archive.writestr(info, file.read_bytes())
    print(f"{len(files) + 1} archive entries; sha256 {sha256(ARCHIVE.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
