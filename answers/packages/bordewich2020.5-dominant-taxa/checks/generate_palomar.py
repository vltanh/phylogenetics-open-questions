"""Regenerate or compare the statements exported to Comparator."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
PROOF = LEAN / "DominantTaxa"
OUTPUT = LEAN / "palomar" / "DominantTaxa"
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
        source = item["source"]
        decl = re.search(
            r"^(?:@\[simp\] )?(?:theorem|lemma) " + re.escape(source) + r"\b",
            text,
            re.MULTILINE,
        )
        statement = re.split(r" :=(?: by\b|\n)", text[decl.end() :], maxsplit=1)[0].rstrip()
        assert "\ntheorem" not in statement
        scope = ""
        if item["module"] == "Clean" and source != "insertion_rows":
            scope = "variable {P : Table} {X C : Nodes} {a b c : ℕ}"
        yield item, scope, statement


def generated():
    items = list(signatures())
    for which in ("Challenge", "Solution"):
        module = "LayoutDefs" if which == "Challenge" else "Anchors"
        code = (
            "module\n\npublic import DominantTaxa."
            + module
            + "\n\n@[expose] public section\n"
        )
        code += "namespace DominantTaxaChallenge\n\nopen Finset DominantTaxa\n"
        current = None
        for item, scope, statement in items:
            if current != scope:
                if current is not None:
                    code += "end\n"
                code += "\nsection\n\n"
                if scope:
                    code += scope + "\n\n"
                current = scope
            explicit = args(statement)
            term = (
                "sorry"
                if which == "Challenge"
                else "exact DominantTaxa."
                + item["source"]
                + (" " + explicit if explicit else "")
            )
            code += (
                "theorem " + item["target"] + statement + " := by\n  " + term + "\n\n"
            )
        code += "end\n\nend DominantTaxaChallenge\n"
        yield OUTPUT / (which + ".lean"), code
    cfg = {
        "challenge_module": "DominantTaxa.Challenge",
        "solution_module": "DominantTaxa.Solution",
        "theorem_names": ["DominantTaxaChallenge." + x["target"] for x, _, _ in items],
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
