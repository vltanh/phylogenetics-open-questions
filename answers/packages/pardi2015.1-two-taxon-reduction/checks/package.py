"""Rebuild the standalone source archive, or confirm that it matches the source files."""
from argparse import ArgumentParser
import gzip
from io import BytesIO
import json
from pathlib import Path
import re
import tarfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission" / "palomar-source.tar.gz"
LEAN = ROOT / "lean"
MODULE = "NelpPairs"
PALOMAR = LEAN / "palomar" / MODULE


def signature(text):
    return re.findall(r"(?ms)^theorem (.*?) := by\n", text)


def verify_sources():
    library_definitions = (LEAN / MODULE / "Defs.lean").read_text()
    modules = list((LEAN / MODULE).glob("*.lean"))
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    assert "public import NelpPairs.Construction" in challenge
    construction = (LEAN / MODULE / "Construction.lean").read_text()
    assert "public import NelpPairs.Defs" in construction
    assert "def graph " in construction and "def spectrum " in construction
    assert "def Indistinguishable " in library_definitions
    assert "import NelpPairs.Counterexample" in solution
    assert signature(challenge) == signature(solution)
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert config["theorem_names"] == [
        f"{MODULE}Challenge.{result.split()[0]}" for result in signature(solution)
    ]
    library = "\n".join(path.read_text() for path in modules)
    for target in signature(solution):
        name = target.split()[0]
        assert re.search(rf"(?m)^theorem {name}\b", library), name
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom)\b", library + "\n" + solution)
    assert (LEAN / "scripts" / "Audit.lean").is_file()
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert all(re.fullmatch(r"[0-9a-f]{40}", pin["rev"]) for pin in manifest["packages"])


def build_archive():
    inputs = {
        source.relative_to(LEAN).as_posix(): source
        for source in LEAN.rglob("*")
        if source.is_file() and ".lake" not in source.relative_to(LEAN).parts
    }
    for base in ("docs", "checks"):
        inputs.update({
            source.relative_to(ROOT).as_posix(): source
            for source in (ROOT / base).iterdir()
            if source.is_file() and source.name != "package.py"
        })
    raw = BytesIO()
    with gzip.GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as stream:
        with tarfile.open(fileobj=stream, mode="w") as tar:
            for name, path in sorted(inputs.items()):
                content = path.read_bytes()
                entry = tarfile.TarInfo(name)
                entry.size = len(content)
                entry.mode = 0o644
                tar.addfile(entry, BytesIO(content))
    return raw.getvalue()


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    verify_sources()
    source = build_archive()
    if args.check:
        assert ARCHIVE.read_bytes() == source, "standalone archive differs from the checkout"
    else:
        ARCHIVE.write_bytes(source)
    print("Matching target signatures, full dependency pins and standalone source")
