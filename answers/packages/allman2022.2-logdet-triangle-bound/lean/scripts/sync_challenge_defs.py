#!/usr/bin/env python3
"""Check shared theorem-free definitions and exact Palomar statement alignment.

The challenge imports the same Defs and LogDefs modules as the library. There is
no copied block to rewrite. --check is accepted for the repository's CI protocol.
"""

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def without_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def signature(text, name):
    start = text.index("theorem " + name)
    end = text.index(" := by", start)
    return " ".join(text[start:end].split())


def main():
    if any(arg != "--check" for arg in sys.argv[1:]):
        raise SystemExit("Usage: sync_challenge_defs.py [--check]")
    definitions = ("LogDetBound.Defs", "LogDetBound.LogDefs")
    for module in definitions:
        path = ROOT / (module.replace(".", "/") + ".lean")
        text = without_comments(path.read_text())
        assert not re.search(r"\b(theorem|lemma|axiom|sorry)\b", text), path
        local_imports = re.findall(r"^import (LogDetBound\.[\w.]+)$", text, re.M)
        assert set(local_imports).issubset(definitions), (path, local_imports)
    challenge = (ROOT / "palomar/LogDetBound/Challenge.lean").read_text()
    solution = (ROOT / "palomar/LogDetBound/Solution.lean").read_text()
    local_imports = re.findall(r"^import (LogDetBound\.[\w.]+)$", challenge, re.M)
    assert set(local_imports) == {"LogDetBound.LogDefs"}
    assert "import LogDetBound.Challenge" not in solution
    records = json.loads((ROOT / "scripts/statement_manifest.json").read_text())
    for row in records:
        name = row["name"]
        lib = (ROOT / ("LogDetBound/" + row["module"] + ".lean")).read_text()
        expected = signature(lib, name).replace(
            "theorem " + name,
            "theorem " + name + " {ι : Type*} [Fintype ι] [DecidableEq ι]"
            + (" [Nonempty ι]" if row["nonempty"] else ""), 1)
        assert signature(challenge, name) == expected, ("challenge", name)
        assert signature(solution, name) == expected, ("solution", name)
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(records)
    for path in list((ROOT / "LogDetBound").glob("*.lean")) + [ROOT / "palomar/LogDetBound/Solution.lean"]:
        assert not re.search(r"\b(sorry|axiom)\b", without_comments(path.read_text())), path
    print(f"Shared definition closure is theorem-free; {len(records)} exact statements match;")
    print("no proof placeholders or new axioms in the library/Solution.")


if __name__ == "__main__":
    main()
