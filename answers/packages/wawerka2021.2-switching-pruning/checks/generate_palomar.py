"""Regenerate or compare the statements exported to Comparator."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
PROOF = LEAN / "SwitchingPruning"
OUTPUT = LEAN / "palomar" / "SwitchingPruning"
MAP = Path(__file__).with_name("target-map.json")


def args(stmt):
    s = stmt.strip()
    names = []
    while s[0] in "({[":
        d = {"(": ")", "{": "}", "[": "]"}[s[0]]
        lev = 1
        for i in range(1, len(s)):
            lev += (s[i] == s[0]) - (s[i] == d)
            if not lev:
                break
        if s[0] == "(":
            names.extend(s[1:i].split(":")[0].strip().split())
        s = s[i + 1 :].strip()
    assert s.startswith(":"), s
    return " ".join(names)


def signatures():
    for item in json.loads(MAP.read_text()):
        text = (PROOF / (item["module"] + ".lean")).read_text()
        src = item["source"]
        decl = re.search(
            r"^(?:@\[simp\] )?theorem " + re.escape(src) + r"\b", text, re.MULTILINE
        )
        sign = re.split(r" := by\s*\n", text[decl.end() :], maxsplit=1)[0].rstrip()
        yield item["target"], "theorem " + item["target"] + sign + " := by", src


def generated():
    items = list(signatures())
    for which in ("Challenge", "Solution"):
        modules = ["DPDefs"] if which == "Challenge" else ["Main"]
        imports = "".join("public import SwitchingPruning." + m + "\n" for m in modules)
        code = (
            "module\n\n" + imports + "\n"
            "@[expose] public section\nnamespace SwitchingPruningChallenge\n"
            "open SwitchingPruning\n\nvariable {n m : ℕ} (G : CubicGraph n m)\n\n"
        )
        for name, signature, src in items:
            explicit = args(signature.split("theorem " + name, 1)[1])
            if re.search(r"\bG\b", signature):
                explicit = ("G " + explicit).strip()
            term = (
                "sorry"
                if which == "Challenge"
                else "exact SwitchingPruning."
                + src
                + (" " + explicit if explicit else "")
            )
            code += signature + "\n  " + term + "\n\n"
        yield OUTPUT / (which + ".lean"), code + "end SwitchingPruningChallenge\n"
    cfg = {
        "challenge_module": "SwitchingPruning.Challenge",
        "solution_module": "SwitchingPruning.Solution",
        "theorem_names": ["SwitchingPruningChallenge." + x for x, _, _ in items],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    yield OUTPUT / "comparator.json", json.dumps(cfg, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    for path, source in generated():
        if options.check:
            assert path.read_text() == source, path
        else:
            path.write_text(source)
