"""Regenerate or compare the statements exported to Comparator."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
PROOF = LEAN / "MedianBarrier"
OUTPUT = LEAN / "palomar" / "MedianBarrier"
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
        prefix = text[: decl.start()]
        scope = "\n".join(
            re.findall(
                r"^(?:variable [^\n]+(?:\n    [\[\{][^\n]*)*|open scoped Classical$)",
                prefix,
                re.MULTILINE,
            )
        )
        yield item, scope, statement


def generated():
    items = list(signatures())
    for which in ("Challenge", "Solution"):
        module = "WordDefs" if which == "Challenge" else "Transfer"
        code = (
            "module\n\npublic import MedianBarrier."
            + module
            + "\n\n@[expose] public section\n"
        )
        code += "namespace MedianBarrierChallenge\n\nopen Finset MedianBarrier\n"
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
                else "exact MedianBarrier."
                + item["source"]
                + (" " + explicit if explicit else "")
            )
            code += (
                "theorem " + item["target"] + statement + " := by\n  " + term + "\n\n"
            )
        code += "end\n\nend MedianBarrierChallenge\n"
        yield OUTPUT / (which + ".lean"), code
    cfg = {
        "challenge_module": "MedianBarrier.Challenge",
        "solution_module": "MedianBarrier.Solution",
        "theorem_names": ["MedianBarrierChallenge." + x["target"] for x, _, _ in items],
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
