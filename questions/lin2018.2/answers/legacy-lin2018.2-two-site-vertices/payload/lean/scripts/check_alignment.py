#!/usr/bin/env python3
"""Text-only definition/signature and proof-hole checks. Never runs Lean."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "palomar/TwoSiteVertices"


def block(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("\n-- END SHARED DEFINITIONS", 1)[0]


def body(path):
    return path.read_text().split("namespace TwoSiteVertices\n", 1)[1].rsplit(
        "\nend TwoSiteVertices", 1)[0].strip()


def headers(text):
    return {m.group(1): " ".join(m.group(0).split())
            for m in re.finditer(r"(?ms)^theorem\s+(\w+)\b.*?\s*:=\s*by", text)}


def code_only(text):
    return re.sub(r"--[^\n]*", "", re.sub(r"/\-.*?\-/", "", text, flags=re.S))


def main():
    challenge = (PACKAGE / "Challenge.lean").read_text()
    solution = (PACKAGE / "Solution.lean").read_text()
    expected = body(ROOT / "TwoSiteVertices/Defs.lean") + "\n\n" + body(
        ROOT / "TwoSiteVertices/TreeDefs.lean")
    assert block(challenge) == block(solution) == expected, "Independent definition copies differ"
    assert "import TwoSiteVertices" not in challenge, "Challenge imports proof library"
    ch, so = headers(challenge), headers(solution)
    config = json.loads((PACKAGE / "comparator.json").read_text())
    names = [name.split(".")[-1] for name in config["theorem_names"]]
    assert set(ch) == set(so) == set(names), "Comparator targets differ"
    for name in names:
        assert ch[name] == so[name], f"Signature mismatch: {name}"
    libraries = list((ROOT / "TwoSiteVertices").glob("*.lean"))
    for path in libraries + [PACKAGE / "Solution.lean"]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code_only(path.read_text())), path
    assert len(re.findall(r"\bsorry\b", code_only(challenge))) == len(names)
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    assert 'rev = "v4.37.0-rc1"' in (ROOT / "lakefile.toml").read_text()
    print(f"PASS: identical independent definitions; {len(names)} exact Challenge/Solution signatures")
    print(f"PASS: {len(libraries)} proof modules and Solution contain no holes or extra axioms")
    print("This is a source check. Lean compilation and the Palomar comparator were not run.")


if __name__ == "__main__":
    main()
