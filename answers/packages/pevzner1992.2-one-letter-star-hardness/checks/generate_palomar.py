"""Regenerate or compare the statements exported to Comparator."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
PROOF = LEAN / "StarGuide"
OUTPUT = LEAN / "palomar" / "StarGuide"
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
            r"^(?:theorem|lemma) " + re.escape(source) + r"\b", text, re.MULTILINE
        )
        statement = re.split(r" := by\s+", text[decl.end() :], maxsplit=1)[0].rstrip()
        assert "\ntheorem" not in statement
        prefix = text[: decl.start()]
        scope = "\n".join(
            re.findall(
                r"^(?:variable [^\n]+(?:\n    [\[\{][^\n]*)*|open scoped Classical$)",
                prefix,
                re.MULTILINE,
            )
        )
        variables = []
        if item["module"] == "Bits":
            variables = [
                v
                for v in ("A", "w", "x", "y")
                if re.search(r"\b" + v + r"\b", statement)
            ]
        yield item, scope, variables, statement


def generated():
    items = list(signatures())
    for which in ("Challenge", "Solution"):
        module = "Structures" if which == "Challenge" else "Approximation"
        code = (
            "module\n\npublic import StarGuide."
            + module
            + "\n\n@[expose] public section\n"
        )
        code += "namespace StarGuideChallenge\n\nopen Finset StarGuide\n"
        current = None
        for item, scope, variables, statement in items:
            if current != scope:
                if current is not None:
                    code += "end\n"
                code += "\nsection\n\n"
                if scope:
                    code += scope + "\n\n"
                current = scope
            explicit = " ".join(variables + [args(statement)]).strip()
            term = (
                "sorry"
                if which == "Challenge"
                else "exact StarGuide."
                + item["source"]
                + (" " + explicit if explicit else "")
            )
            code += (
                "theorem " + item["target"] + statement + " := by\n  " + term + "\n\n"
            )
        code += "end\n\nend StarGuideChallenge\n"
        yield OUTPUT / (which + ".lean"), code
    cfg = {
        "challenge_module": "StarGuide.Challenge",
        "solution_module": "StarGuide.Solution",
        "theorem_names": ["StarGuideChallenge." + x["target"] for x, _, _, _ in items],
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
