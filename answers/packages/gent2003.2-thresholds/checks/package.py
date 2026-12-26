"""Make a deterministic standalone Palomar submission with Lake files at its root."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


def package():
    root = Path(__file__).resolve().parents[1]
    sources = {}
    for part in ("lean", "checks", "docs"):
        for path in (root / part).rglob("*"):
            if path.name == "package.py" or path.relative_to(root).as_posix() == "lean/scripts/Audit.lean":
                continue
            if path.is_file() and "__pycache__" not in path.parts and ".lake" not in path.parts:
                rel = path.relative_to(root / "lean") if part == "lean" else path.relative_to(root)
                sources[rel.as_posix()] = path
    for name in ("README.md", "LICENSE"):
        sources[name] = root / name
    archive = root / "submission.zip"
    with ZipFile(archive, "w", compression=ZIP_DEFLATED) as out:
        for name, path in sorted(sources.items()):
            info = ZipInfo(name, date_time=(2026, 1, 1, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            out.writestr(info, path.read_bytes(), compress_type=ZIP_DEFLATED)
    with ZipFile(archive) as out:
        assert out.testzip() is None
        assert set(out.namelist()) == set(sources)
        for name, path in sources.items():
            assert out.read(name) == path.read_bytes()
    digest = sha256(archive.read_bytes()).hexdigest()
    (root / "submission.sha256").write_text(f"{digest}  submission.zip\n")


if __name__ == "__main__":
    package()
