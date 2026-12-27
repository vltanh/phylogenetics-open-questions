"""Build or verify the deterministic standalone source archive."""

from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
from tarfile import TarInfo, open as tar_open

root = Path(__file__).resolve().parents[1]
lean = root / "lean" if (root / "lean/lakefile.toml").is_file() else root
archive = root / "submission" / "palomar-source.tar.gz"
checksum = archive.with_name("palomar-source.sha256")
package = "HaplotypeRounding"


def signatures(text):
    return re.findall(r"^theorem .*? := by", text, re.MULTILINE | re.DOTALL)


def verify_sources():
    palomar = lean / "palomar" / package
    main = (lean / package / "Results.lean").read_text()
    challenge = (palomar / "Challenge.lean").read_text()
    solution = (palomar / "Solution.lean").read_text()
    assert main == solution
    statements = signatures(solution)
    assert statements and statements == signatures(challenge)
    names = [f"{package}.{declaration.split()[1]}" for declaration in statements]
    config = json.loads((palomar / "comparator.json").read_text())
    assert config["theorem_names"] == names
    assert not re.search(r"\b(sorry|admit)\b", main)
    manifest = json.loads((lean / "lake-manifest.json").read_text())
    assert all(re.fullmatch(r"[0-9a-f]{40}", pin["rev"]) for pin in manifest["packages"])


def archive_bytes():
    inputs = {name: lean / name for name in (
        "LICENSE", "README.md", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    )}
    for base, folders in (
        (lean, (package, "palomar", "scripts")),
        (root, ("docs", "checks")),
    ):
        for folder in folders:
            for path in (base / folder).rglob("*"):
                relative = path.relative_to(base)
                if path.is_file() and not {".lake", "__pycache__"}.intersection(relative.parts):
                    inputs[relative.as_posix()] = path
    raw = BytesIO()
    with GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as stream:
        with tar_open(fileobj=stream, mode="w") as tar:
            for name, path in sorted(inputs.items()):
                content = path.read_bytes()
                entry = TarInfo(name)
                entry.size = len(content)
                entry.mode = 0o644
                tar.addfile(entry, BytesIO(content))
    return raw.getvalue()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    verify_sources()
    source = archive_bytes()
    digest = f"{sha256(source).hexdigest()}  {archive.name}\n"
    if args.check:
        assert archive.read_bytes() == source, "standalone archive differs from the checkout"
        assert checksum.read_text() == digest
    else:
        archive.parent.mkdir(exist_ok=True)
        archive.write_bytes(source)
        checksum.write_text(digest)
    print(digest.strip())


if __name__ == "__main__":
    main()
