"""Create a deterministic standalone archive and SHA-256 manifests."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean" if (ROOT / "lean/lakefile.toml").is_file() else ROOT
ARCHIVE = ROOT / "palomar-source.zip"


def sources():
    for name in ("README.md", "LEAN.md", "LICENSE", "scripts/budgeted_routes.py", "scripts/pack.py"):
        yield name, ROOT / name
    for directory in ("checks", "docs"):
        for path in (ROOT / directory).rglob("*"):
            relative = path.relative_to(ROOT)
            if path.is_file() and all(not part.startswith(".") for part in relative.parts):
                if "__pycache__" not in relative.parts:
                    yield relative.as_posix(), path
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "scripts/Audit.lean"):
        yield name, LEAN / name
    for directory in ("BudgetedRoutes", "palomar/BudgetedRoutes"):
        for path in (LEAN / directory).rglob("*"):
            if path.is_file():
                yield path.relative_to(LEAN).as_posix(), path


def write_member(archive, relative, data):
    entry = ZipInfo(f"BudgetedRoutes-source/{relative}", date_time=(1980, 1, 1, 0, 0, 0))
    entry.external_attr = 0o100644 << 16
    archive.writestr(entry, data, ZIP_DEFLATED, compresslevel=9)


def main():
    checksums = []
    with ZipFile(ARCHIVE, "w") as archive:
        for relative, path in sorted(sources()):
            data = path.read_bytes()
            checksums.append(f"{sha256(data).hexdigest()}  {relative}\n")
            write_member(archive, relative, data)
        write_member(archive, "SHA256SUMS", "".join(checksums).encode("ascii"))
    digest = sha256(ARCHIVE.read_bytes()).hexdigest()
    ARCHIVE.with_suffix(".zip.sha256").write_text(f"{digest}  {ARCHIVE.name}\n", encoding="ascii")


if __name__ == "__main__":
    main()
