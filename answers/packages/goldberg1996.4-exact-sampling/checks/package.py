"""Build a reproducible standalone source archive."""

from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tarfile import TarInfo, open as open_tar

root = Path(__file__).resolve().parents[1]
paths = [root / "README.md"]
for directory in ("checks", "docs", "lean"):
    paths.extend(path for path in (root / directory).rglob("*") if path.is_file()
                 and not {".lake", "__pycache__"}.intersection(path.relative_to(root).parts))
data = {path.relative_to(root).as_posix(): path.read_bytes() for path in paths}
license_path = root / "LICENSE"
if not license_path.is_file():
    license_path = root.parents[2] / "LICENSE"
data["LICENSE"] = license_path.read_bytes()

submission = root / "submission"
submission.mkdir(exist_ok=True)
archive = submission / "palomar-submission.tar.gz"
with archive.open("wb") as output, GzipFile(fileobj=output, mode="wb", filename="", mtime=0) as stream:
    with open_tar(fileobj=stream, mode="w") as bundle:
        for path, contents in sorted(data.items()):
            member = TarInfo(f"{root.name}/{path}")
            member.mode = 0o644
            member.size = len(contents)
            bundle.addfile(member, BytesIO(contents))
with open_tar(archive) as bundle:
    assert {x.name for x in bundle} == {f"{root.name}/{path}" for path in data}
    for path, contents in data.items():
        assert bundle.extractfile(f"{root.name}/{path}").read() == contents
digest = sha256(archive.read_bytes()).hexdigest()
(submission / "SHA256SUMS").write_text(f"{digest}  {archive.name}\n")
print(f"Standalone archive SHA-256 {digest}")
