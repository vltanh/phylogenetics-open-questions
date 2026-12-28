"""Build the standalone pinned source archive and check its manifest."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-source.zip"
PREFIX = "GusfieldAlleleParity-source"


def write_file(archive, name, data):
    entry = ZipInfo(f"{PREFIX}/{name}", date_time=(2026, 12, 2, 0, 0, 0))
    entry.compress_type = ZIP_DEFLATED
    entry.external_attr = 0o100644 << 16
    archive.writestr(entry, data)


def main():
    files = [ROOT / "LEAN.md", ROOT / "README.md"]
    for directory in ("checks", "docs", "lean"):
        files.extend(path for path in (ROOT / directory).rglob("*")
                     if path.is_file() and not any(
                         parent.startswith(".") or parent == "__pycache__"
                         for parent in path.relative_to(ROOT).parts))
    files = {path.relative_to(ROOT).as_posix(): path.read_bytes()
             for path in sorted(files)}
    manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n"
                       for name, data in files.items()).encode()
    with ZipFile(ARCHIVE, "w") as archive:
        for name, data in files.items():
            write_file(archive, name, data)
        write_file(archive, "SHA256SUMS", manifest)
    with ZipFile(ARCHIVE) as archive:
        assert archive.testzip() is None
        assert archive.read(f"{PREFIX}/SHA256SUMS") == manifest
        for name, data in files.items():
            assert archive.read(f"{PREFIX}/{name}") == data
    print(f"Verified {len(files)} archived files, manifest, and integrity")
    digest = sha256(ARCHIVE.read_bytes()).hexdigest()
    ARCHIVE.with_suffix(".zip.sha256").write_text(f"{digest}  {ARCHIVE.name}\n")
    print(f"Archive SHA-256 {digest}")


if __name__ == "__main__":
    main()
