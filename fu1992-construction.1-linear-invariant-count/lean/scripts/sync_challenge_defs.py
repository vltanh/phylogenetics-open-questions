#!/usr/bin/env python3
"""Synchronize independent definitions and theorem headers; never runs Lean."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
TARGETS = [
    ("Main", "TransversionCount", ["source_parameterization", "positive_interpolation",
        "elementary_from_positive"]),
    ("Main", "TransversionCount.Tree", ["source_model_exact", "complete_observable_basis",
        "complete_pattern_basis", "tensor_basis_inverse", "count_formula", "count_recurrence",
        "exact_merge_count", "sharp_minimum", "sharp_equality", "caterpillar_attainment"]),
    ("Network", "TransversionCount.Tree", ["source_iff_ordinary"]),
    ("Coordinates", "TransversionCount.Tree", ["conditional_iff_root_distributions",
        "inverseObservableMap_observableMap", "pattern_relation", "pattern_dimension"]),
    ("Counting", "TransversionCount.Tree", ["singleton_counts"]),
    ("Extremum", "TransversionCount", ["extremal_factorization", "growthGap_nonnegative",
        "growthGap_positive"]),
    ("Unrooted", "TransversionCount.Packet", ["eleven_states", "kind_merge", "allows_merge",
        "allows_initial", "accepts_swap", "accepts_rotation"]),
    ("Unrooted", "TransversionCount.Tree", ["edgeViews_zero_iff", "rootViews_zero_iff",
        "view_relation", "weak_pattern_basis", "packetCount_eq_recursive", "weak_dimension_count"]),
    ("UnrootedCaterpillar", "TransversionCount.Packet", ["caterpillar_step"]),
    ("UnrootedCaterpillar", "TransversionCount.Tree", ["comb_packet_counts", "weak_caterpillar_closed"]),
]


def header(module, name):
    src = (ROOT/"TransversionCount"/(module+".lean")).read_text()
    match = re.search(r"^theorem "+re.escape(name)+r"\b[\s\S]*? :=", src, re.M)
    if not match:
        raise ValueError("Missing theorem "+name)
    return match.group()[:-3]


def explicit_binders(hdr, name):
    tail = hdr[len("theorem "+name):]
    names, i = [], 0
    while i < len(tail):
        if tail[i].isspace():
            i += 1
            continue
        if tail[i] == ":":
            break
        opening = tail[i]
        closer = {"(": ")", "[": "]", "{": "}"}[opening]
        depth, j = 1, i+1
        while depth:
            if tail[j] == opening:
                depth += 1
            elif tail[j] == closer:
                depth -= 1
            j += 1
        if opening == "(":
            names.extend(tail[i+1:j-1].split(":", 1)[0].split())
        i = j
    return names


def outputs():
    defs = (ROOT/"TransversionCount/Defs.lean").read_text()
    extra = (ROOT/"TransversionCount/UnrootedDefs.lean").read_text()
    shared = (defs.removeprefix("import Mathlib\n").strip()+"\n\n"+
              extra.removeprefix("import TransversionCount.Defs\n").strip())
    challenge = ["import Mathlib\n\n/-! Independent challenge: only listed theorem proofs are holes. -/\n\n",
                 "-- BEGIN SHARED DEFINITIONS\n", shared, "\n-- END SHARED DEFINITIONS\n\n"]
    solution = ["import TransversionCount.Main\n\n/-! Complete source-reviewed solutions; uncompiled. -/\n\n",
                "noncomputable section\nopen scoped BigOperators\n\n"]
    for out in (challenge, solution):
        out.append("namespace TransversionCountChallenge\n\nopen TransversionCount TransversionCount.Tree TransversionCount.Packet\n\n")
    names = []
    audit = ["import TransversionCount.Main\n\n-- Deferred transitive axiom audit; not executed.\n\n"]
    for module, namespace, targets in TARGETS:
        for name in targets:
            hdr = header(module, name)
            challenge.append(hdr+" := by\n  sorry\n\n")
            args = " ".join("("+x+" := "+x+")" for x in explicit_binders(hdr, name))
            solution.append(hdr+" := by\n  exact "+namespace+"."+name+" "+args+"\n\n")
            names.append("TransversionCountChallenge."+name)
            audit.append("#print axioms "+namespace+"."+name+"\n")
    for out in (challenge, solution):
        out.append("end TransversionCountChallenge\n")
    comparator = {"challenge_module": "TransversionCount.Challenge",
                  "solution_module": "TransversionCount.Solution", "theorem_names": names,
                  "definition_names": [],
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    return {"palomar/TransversionCount/Challenge.lean": "".join(challenge),
            "palomar/TransversionCount/Solution.lean": "".join(solution),
            "palomar/TransversionCount/comparator.json": json.dumps(comparator, indent=2)+"\n",
            "scripts/Audit.lean": "".join(audit)}


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("Usage: sync_challenge_defs.py [--check]")
    for rel, body in outputs().items():
        path = ROOT/rel
        if sys.argv[1:]:
            if not path.exists() or path.read_text() != body:
                raise SystemExit("OUT OF SYNC: "+rel)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body)
    print("Definitions and all 37 theorem headers are synchronized.")


if __name__ == "__main__":
    main()
