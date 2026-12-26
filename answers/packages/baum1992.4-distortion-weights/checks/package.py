"""Build or verify the reproducible Palomar source archive without invoking Lean."""

import argparse
import hashlib
import io
import json
import re
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LIBRARY = LEAN / "DistortionWeights"
PALOMAR = LEAN / "palomar" / "DistortionWeights"


def shared_definitions(path):
    contents = path.read_text()
    return contents.split("-- BEGIN SHARED DEFINITIONS", 1)[1].split("-- END SHARED DEFINITIONS")[0]


def signatures(path):
    return re.findall(r"^theorem (\w+.*?) := by", path.read_text(), re.M | re.S)


def verify_sources():
    main = LIBRARY / "Main.lean"
    challenge = PALOMAR / "Challenge.lean"
    solution = PALOMAR / "Solution.lean"
    assert shared_definitions(LIBRARY / "Defs.lean") == shared_definitions(challenge)
    assert signatures(main) == signatures(challenge) == signatures(solution)
    theorem_names = [f"DistortionWeightsChallenge.{sig.split()[0]}" for sig in signatures(main)]
    comparator = json.loads((PALOMAR / "comparator.json").read_text())
    assert comparator["theorem_names"] == theorem_names
    modules = [*LIBRARY.glob("*.lean"), *PALOMAR.glob("*.lean")]
    assert all(path.read_text().startswith("module\n") for path in modules)
    assert all(not re.search(r"^\s*(sorry|admit)\b", path.read_text(), re.M)
               for path in modules if path != challenge)
    assert all(name in (PALOMAR / "formalization.yaml").read_text() for name in theorem_names)


def build_archive():
    entries = {
        str(path.relative_to(LEAN)): path
        for path in LEAN.rglob("*")
        if path.is_file() and not any(part.startswith(".") for part in path.relative_to(LEAN).parts)
    }
    for name in ("docs/paper.tex", "docs/paper.pdf", "docs/CREDITS.md", "docs/REPORT.md",
                 "checks/verify.py", "checks/distortion_weights.py"):
        entries[name] = ROOT / name
    entries["LICENSE"] = ROOT.parents[2] / "LICENSE"

    contents = io.BytesIO()
    with ZipFile(contents, "w") as out:
        for name, path in sorted(entries.items()):
            entry = ZipInfo(name)
            entry.external_attr = 0o644 << 16
            out.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    return contents.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    verify_sources()
    contents = build_archive()
    archive = ROOT / "submission.zip"
    checksum = ROOT / "submission.sha256"
    expected = f"{hashlib.sha256(contents).hexdigest()}  {archive.name}\n"
    if args.check:
        assert archive.read_bytes() == contents
        assert checksum.read_text() == expected
    else:
        archive.write_bytes(contents)
        checksum.write_text(expected)
    print(expected.strip())


if __name__ == "__main__":
    main()
