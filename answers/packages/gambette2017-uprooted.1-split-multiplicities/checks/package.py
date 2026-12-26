"""Build and verify the reproducible, self-contained source/PDF submission archive."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
OUTPUTS = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256"}
IGNORED_PARTS = {"__pycache__", ".lake", ".git"}
IGNORED_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz"}


def payload():
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if str(rel) in OUTPUTS or any(p in IGNORED_PARTS for p in rel.parts):
            continue
        if any(path.name.endswith(s) for s in IGNORED_SUFFIXES):
            continue
        yield rel.as_posix(), path.read_bytes()


def main():
    files = dict(payload())
    manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n"
                       for name, data in files.items()).encode()
    (ROOT / "MANIFEST.sha256").write_bytes(manifest)
    files["MANIFEST.sha256"] = manifest
    archive = ROOT / "submission.zip"
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(files.items()):
            info = ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, data, compresslevel=9)
    with ZipFile(archive) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == set(files)
        for name, data in files.items():
            assert z.read(name) == data, name
    digest = sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.zip.sha256").write_text(f"{digest}  submission.zip\n")
    print(f"Verified {len(files)} archive entries; SHA-256 {digest}")


if __name__ == "__main__":
    main()
