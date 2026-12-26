#!/usr/bin/env python3
"""Build and check the standalone source archive, without invoking Lean."""
import argparse
import hashlib
import io
import json
import re
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

NAME = "ClockRegions"
ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def verify_sources():
    pal = LEAN / "palomar" / NAME
    challenge = (pal / "Challenge.lean").read_text()
    solution = (pal / "Solution.lean").read_text()
    assert f"public import {NAME}.Defs" in challenge
    assert f"public import {NAME}.Main" in solution
    headers = re.findall(r"^theorem (\w+)(.*?) := by\n  sorry$", challenge, re.M | re.S)
    assert headers
    ids = [f"{NAME}Challenge.{n}" for n, _ in headers]
    assert ids == json.loads((pal / "comparator.json").read_text())["theorem_names"]
    sources = list((LEAN / NAME).glob("*.lean"))
    lib = "\n".join(path.read_text() for path in sources)
    for n, signature in headers:
        target = f"theorem {n}{signature} :="
        assert target + " by" in lib
        assert target + f"\n  {NAME}.{n}" in solution
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", lib + solution)


def archive():
    entries = {str(path.relative_to(LEAN)): path for path in LEAN.rglob("*")
               if path.is_file() and not any(part.startswith(".") for part in path.relative_to(LEAN).parts)}
    entries.update({f"docs/{name}": ROOT / "docs" / name for name in ("paper.pdf", "paper.tex", "CREDITS.md", "REPORT.md")})
    entries["LICENSE"] = ROOT / "docs" / "LICENSE"
    entries.update({f"checks/{path.name}": path for path in (ROOT / "checks").glob("*.py")
                    if path.name != "package.py"})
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
