#!/usr/bin/env python3
"""Build and check the standalone source archive, without invoking Lean."""
import argparse
import hashlib
import io
import json
import re
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

NAME = "ParametricIntersections"
ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def source_block(path):
    text = path.read_text()
    start = text.index("-- BEGIN SHARED DEFINITIONS")
    end = text.index("-- END SHARED DEFINITIONS")
    return text[start:end]


def signatures(path):
    return re.findall(r"^theorem (\w+.*?)(?: :=)", path.read_text(), re.M | re.S)


def verify_sources():
    definition = LEAN / NAME / "Defs.lean"
    main = LEAN / NAME / "Main.lean"
    pal = LEAN / "palomar" / NAME
    challenge = pal / "Challenge.lean"
    solution = pal / "Solution.lean"
    assert source_block(definition) == source_block(challenge)
    assert signatures(main) == signatures(challenge) == signatures(solution)
    names = [block.split()[0] for block in signatures(main)]
    comparator = json.loads((pal / "comparator.json").read_text())
    assert comparator["theorem_names"] == [f"{NAME}Challenge.{name}" for name in names]
    assert main.read_text().count("\n  sorry") == 6
    assert all(path.read_text().startswith("module\n") for path in LEAN.rglob("*.lean"))


def archive():
    entries = {str(path.relative_to(LEAN)): path for path in LEAN.rglob("*")
               if path.is_file() and not any(part.startswith(".") for part in path.relative_to(LEAN).parts)}
    entries.update({f"docs/{name}": ROOT / "docs" / name for name in ("paper.pdf", "paper.tex", "CREDITS.md")})
    entries["LICENSE"] = ROOT.parents[2] / "LICENSE"
    content = io.BytesIO()
    with ZipFile(content, "w") as out:
        for name, path in sorted(entries.items()):
            entry = ZipInfo(name)
            entry.external_attr = 0o644 << 16
            out.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    return content.getvalue()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    verify_sources()
    contents = archive()
    path = ROOT / "submission.zip"
    checksum = ROOT / "submission.sha256"
    expected = f"{hashlib.sha256(contents).hexdigest()}  {path.name}\n"
    if args.check:
        assert path.read_bytes() == contents
        assert checksum.read_text() == expected
    else:
        path.write_bytes(contents)
        checksum.write_text(expected)
    print(expected.strip())


if __name__ == "__main__":
    main()
