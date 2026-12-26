"""Build or verify the deterministic standalone Palomar source archive."""

from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
from tarfile import TarInfo, open as open_tar


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission" / "palomar-submission.tar.gz"
CHECKSUM = ARCHIVE.with_name("SHA256SUMS")
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar" / "YuleBalance"


def signatures(text):
    return re.findall(r"^theorem .*? := by", text, re.MULTILINE | re.DOTALL)


def verify_sources():
    results = (LEAN / "YuleBalance/Results.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    assert results == solution
    declarations = signatures(solution)
    assert declarations and declarations == signatures(challenge)
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert config["theorem_names"] == [f"YuleBalance.{item.split()[1]}" for item in declarations]
    assert not re.search(r"\b(?:sorry|admit)\b", results)
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert all(re.fullmatch(r"[0-9a-f]{40}", pin["rev"]) for pin in manifest["packages"])


def archive_bytes():
    files = {"README.md": ROOT / "README.md"}
    license_path = ROOT / "LICENSE"
    if not license_path.is_file():
        license_path = ROOT.parents[2] / "LICENSE"
    files["LICENSE"] = license_path
    for folder in ("lean", "docs", "checks"):
        for path in (ROOT / folder).rglob("*"):
            relative = path.relative_to(ROOT)
            if path.is_file() and not {".lake", "__pycache__"}.intersection(relative.parts):
                files[relative.as_posix()] = path
    raw = BytesIO()
    with GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as stream:
        with open_tar(fileobj=stream, mode="w") as archive:
            for name, path in sorted(files.items()):
                content = path.read_bytes()
                entry = TarInfo(f"{ROOT.name}/{name}")
                entry.size = len(content)
                entry.mode = 0o644
                archive.addfile(entry, BytesIO(content))
    return raw.getvalue()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    verify_sources()
    source = archive_bytes()
    digest = f"{sha256(source).hexdigest()}  {ARCHIVE.name}\n"
    if args.check:
        assert ARCHIVE.read_bytes() == source, "standalone archive differs from the checkout"
        assert CHECKSUM.read_text() == digest
    else:
        ARCHIVE.parent.mkdir(exist_ok=True)
        ARCHIVE.write_bytes(source)
        CHECKSUM.write_text(digest)
    print(digest.strip())


if __name__ == "__main__":
    main()
