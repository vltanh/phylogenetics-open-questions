"""Regenerate or compare the statements exported to Comparator."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
PROOF = LEAN / "LogDetBound"
OUTPUT = LEAN / "palomar" / "LogDetBound"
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
        decl = re.search(r"^(?:(?:lemma|theorem) )" + re.escape(src) + r"\b", text, re.MULTILINE)
        sign = text[decl.end() :].split(" :=", 1)[0].rstrip()
        binders = ""
        omit = re.search(r"omit ([^\n]+?) in\n(?:/--.*?-/\n)?\Z", text[: decl.start()])
        if "ι" in sign:
            binders += " {ι : Type*}"
            if not omit or "Fintype" not in omit[1]:
                binders += " [Fintype ι]"
            if not omit or "DecidableEq" not in omit[1] or src == "score_second_moment":
                binders += " [DecidableEq ι]"
            if item["module"] == "Main":
                binders += " [Nonempty ι]"
        if "Ω" in sign:
            binders += " {Ω : Type*} "
            binders += "[Fintype Ω]" if item["module"] == "Moments" else "[MeasurableSpace Ω]"
        if "κ" in sign:
            binders += " {κ : Type*} [Fintype κ]"
        exp_name = "NormedSpace.exp" if item["module"] in {"Clock", "Spectrum"} else "Real.exp"
        sign = re.sub(r"(?<![\w.])exp\b", exp_name, sign)
        yield item["target"], "theorem " + item["target"] + binders + sign + " := by", src


def generated():
    items = list(signatures())
    for which in ("Challenge", "Solution"):
        modules = (
            [
                "DistanceDefs",
                "BasisDefs",
                "Mathlib.Analysis.Matrix.Normed",
                "Mathlib.Analysis.SpecialFunctions.ImproperIntegrals",
            ]
            if which == "Challenge"
            else ["Comparison", "Distances", "MeanModes", "PopulationModes"]
        )
        imports = "".join(
            "public import " + (m if m.startswith("Mathlib.") else "LogDetBound." + m) + "\n"
            for m in modules
        )
        code = (
            "module\n\n" + imports + "\n"
            "@[expose] public section\nnamespace LogDetBoundChallenge\n"
            "open LogDetBound Matrix Filter\nopen MeasureTheory hiding average\nopen scoped BigOperators Topology Matrix.Norms.Operator\n\n"
        )
        for name, signature, src in items:
            explicit = args(signature.split("theorem " + name, 1)[1])
            term = (
                "sorry"
                if which == "Challenge"
                else "exact LogDetBound." + src + (" " + explicit if explicit else "")
            )
            code += signature + "\n  " + term + "\n\n"
        yield OUTPUT / (which + ".lean"), code + "end LogDetBoundChallenge\n"
    cfg = {
        "challenge_module": "LogDetBound.Challenge",
        "solution_module": "LogDetBound.Solution",
        "theorem_names": ["LogDetBoundChallenge." + x for x, _, _ in items],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    yield OUTPUT / "comparator.json", json.dumps(cfg, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    for path, source in generated():
        if parser.parse_args().check:
            assert path.read_text() == source, path
        else:
            path.write_text(source)
