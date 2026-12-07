"""Build and validate the reproducible standalone source ZIP."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
lean = root / "lean" if (root / "lean").is_dir() else root
files = {name: root / name for name in (
    "README.md", "checks/verify.py", "checks/independent.py",
    "checks/independent-results.json", "checks/package_submission.py",
    "docs/paper.tex", "docs/paper.pdf", "docs/source-audit.md",
)}
files.update({name: lean / name for name in (
    "LICENSE", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
)})
for directory in ("QuartetExponent", "palomar", "scripts"):
    for path in (lean / directory).rglob("*"):
        if path.is_file() and path.suffix in {".lean", ".json", ".yaml"}:
            files[path.relative_to(lean).as_posix()] = path

archive = root / "submission.zip"
with ZipFile(archive, "w") as bundle:
    for name, path in sorted(files.items()):
        member = ZipInfo(name, (1980, 1, 1, 0, 0, 0))
        member.create_system = 3
        member.external_attr = 0o100644 << 16
        bundle.writestr(member, path.read_bytes())
with ZipFile(archive) as bundle:
    assert bundle.namelist() == sorted(files)
    assert all(bundle.read(name) == path.read_bytes() for name, path in files.items())


def record(path):
    return f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(root).as_posix()}\n"


digest = root / "submission.zip.sha256"
digest.write_text(record(archive))
manifest = root / "MANIFEST.sha256"
manifest.write_text("".join(record(path) for path in sorted([*files.values(), archive, digest])))
print(digest.read_text(), end="")
