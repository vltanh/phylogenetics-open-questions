"""Build the standalone Lean source archive and a SHA-256 manifest."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
lean = root / "lean" if (root / "lean").is_dir() else root
payload = {name: root / name for name in ("LICENSE", "README.md", "RESEARCH.md")}
payload.update({name: lean / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")})
for base, names in ((root, ("checks", "docs")), (lean, ("LikelihoodPadding", "palomar", "scripts"))):
    for name in names:
        for path in (base / name).rglob("*"):
            relative = path.relative_to(base)
            if path.is_file() and relative.suffix != ".pyc" and "__pycache__" not in relative.parts:
                payload[relative.as_posix()] = path

zip_path = root / "submission.zip"
with ZipFile(zip_path, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
    for name, path in sorted(payload.items()):
        info = ZipInfo(name)
        info.compress_type = ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)

with ZipFile(zip_path) as archive:
    assert set(archive.namelist()) == set(payload)
    for name, path in payload.items():
        assert archive.read(name) == path.read_bytes()

digest = sha256(zip_path.read_bytes()).hexdigest()
hash_path = root / "submission.zip.sha256"
hash_path.write_text(f"{digest}  {zip_path.name}\n")
tracked = set(payload.values()) | {zip_path, hash_path}
(root / "MANIFEST.sha256").write_text("".join(
    f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(root).as_posix()}\n"
    for path in sorted(tracked)
))
print(f"SHA-256 {digest}")
