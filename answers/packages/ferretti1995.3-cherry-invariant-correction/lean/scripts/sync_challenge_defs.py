#!/usr/bin/env python3
"""Synchronize independent Palomar definitions and theorem headers; never runs Lean."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
TARGETS = [
    ("Algebra", "Ring", ["source_quadratics_eq", "row_syzygy", "col_syzygy",
        "crossing_syzygy", "tensor_cherry_invariants", "source_model_cherry_invariants"]),
    ("Algebra", "Domain", ["five_equations_iff"]),
    ("Algebra", "Field", ["completion_frame", "completion_residuals", "completion_self",
        "section_residuals", "section_normalized", "no_polynomial_relation",
        "normalized_bump_residuals"]),
    ("Minimality", "Ring", ["eval_partial_qPolynomial", "residual_euler"]),
    ("Minimality", "Domain", ["syzygy_coefficients_vanish",
        "normalized_syzygy_coefficients_vanish", "no_regular_elimination",
        "no_regular_elimination_normalized"]),
    ("Witness", "Real", ["witness_matches_model", "witness_parameters",
        "witness_normalized", "witness_anchors", "witness_in_chart",
        "witness_cherry_invariants", "normalized_bump_distance",
        "positive_counterexample_family"]),
]
VARIABLES = {
    "Ring": "variable {K : Type*} [CommRing K]",
    "Domain": "variable {K : Type*} [CommRing K] [IsDomain K]",
    "Field": "variable {K : Type*} [Field K]",
    "Real": "",
}


def header(module, name):
    src = (ROOT / "CherryCorrection" / (module + ".lean")).read_text()
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? :=", src, re.M)
    if not match:
        raise ValueError("Missing theorem " + name)
    return match.group()[:-3]


def explicit_binders(hdr, name):
    tail = hdr[len("theorem " + name):]
    names = []
    i = 0
    while i < len(tail):
        if tail[i].isspace():
            i += 1
            continue
        if tail[i] == ':':
            break
        closer = {'(': ')', '[': ']', '{': '}'}[tail[i]]
        opening = tail[i]
        depth = 1
        j = i + 1
        while depth:
            if tail[j] == opening:
                depth += 1
            elif tail[j] == closer:
                depth -= 1
            j += 1
        if opening == '(':
            names.extend(tail[i+1:j-1].split(':', 1)[0].split())
        i = j
    return names


def outputs():
    defs = (ROOT / "CherryCorrection/Defs.lean").read_text()
    shared = defs[defs.index("namespace CherryCorrection"):].strip()
    challenge = ["import Mathlib\n\n/-! Independent challenge: only the listed theorem proofs are holes.\n"
        "The shared definitions are copied byte-for-byte from Defs.lean.\n-/\n\n",
        "-- BEGIN SHARED DEFINITIONS\n", shared, "\n-- END SHARED DEFINITIONS\n\n"]
    solution = ["import CherryCorrection.Main\n\n/-! Solutions checked against the independent Challenge targets. -/\n\n"]
    for dst in (challenge, solution):
        dst.append("namespace CherryCorrectionChallenge\n\nopen CherryCorrection\n\n")
    names = []
    audit = ["import CherryCorrection.Main\nimport CherryCorrection.Solution\n\n-- Reproduce the transitive axiom audit of the original targets.\n\n"]
    for module, section, targets in TARGETS:
        for dst in (challenge, solution):
            dst.append("section " + module + section + "\n" + VARIABLES[section] + "\n\n")
        for name in targets:
            hdr = header(module, name)
            challenge.append(hdr + " := by\n  sorry\n\n")
            args = " ".join("(" + x + " := " + x + ")" for x in explicit_binders(hdr, name))
            solution.append(hdr + " := by\n  exact CherryCorrection." + name + " " + args + "\n\n")
            names.append("CherryCorrectionChallenge." + name)
            audit.append("#print axioms CherryCorrection." + name + "\n")
            audit.append("#print axioms CherryCorrectionChallenge." + name + "\n")
        for dst in (challenge, solution):
            dst.append("end " + module + section + "\n\n")
    for dst in (challenge, solution):
        dst.append("end CherryCorrectionChallenge\n")
    config = {
        "challenge_module": "CherryCorrection.Challenge",
        "solution_module": "CherryCorrection.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        "palomar/CherryCorrection/Challenge.lean": "".join(challenge),
        "palomar/CherryCorrection/Solution.lean": "".join(solution),
        "palomar/CherryCorrection/comparator.json": json.dumps(config, indent=2) + "\n",
        "scripts/Audit.lean": "".join(audit),
    }


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("Usage: sync_challenge_defs.py [--check]")
    checking = sys.argv[1:] == ["--check"]
    for rel, body in outputs().items():
        path = ROOT / rel
        if checking:
            if not path.exists() or path.read_text() != body:
                raise SystemExit("OUT OF SYNC: " + rel)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body)
    print("Palomar definitions and all 28 theorem statements are synchronized.")


if __name__ == "__main__":
    main()
