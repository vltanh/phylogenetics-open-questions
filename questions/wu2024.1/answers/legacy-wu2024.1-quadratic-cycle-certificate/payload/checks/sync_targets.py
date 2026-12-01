#!/usr/bin/env python3
"""Independent copied definitions, exact theorem signatures, and proof copies.

Solution imports only Mathlib and contains the full proofs under its namespace.
In particular, independently copied structures are not incorrectly identified
with the library's nominal structure types by aliasing a library theorem.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Basic", "Necessity", "Reconstruction", "Main"]
TARGETS = [
    "quadratic_of_matches", "bounds_of_matches", "branch_of_matches", "certificate_of_matches",
    "left_extension", "right_extension", "matches_of_edge_factors", "anchor_gamma_domain",
    "anchor_balance", "anchored_reconstruction", "collapsed_reconstruction", "complete_certificate",
    "realizable_iff_certificate", "gamma_inverse", "edge_inverse", "anchored_parameters_unique",
    "collapsed_fiber_necessary", "pivot_independence", "collapsed_interval_nonempty",
    "collapsed_two_distinct_parameters", "inequalities_are_essential", "inadmissible_data_positive"]


def block(text):
    return text.split("namespace CycleCF\n", 1)[1].rsplit("end CycleCF", 1)[0].strip()


def signature(source, name):
    m = re.search(r"(?ms)^theorem " + re.escape(name) + r"\b(.*?)\s*:=", source)
    assert m, name
    return "theorem " + name + m.group(1)


def products():
    defs = block((ROOT / "lean/CycleCF/Defs.lean").read_text())
    proofs = "\n\n".join(block((ROOT / f"lean/CycleCF/{m}.lean").read_text()) for m in MODULES)
    head = "import Mathlib\n\nnoncomputable section\nopen scoped BigOperators\nnamespace CycleCFChallenge\n\n"
    end = "\nend CycleCFChallenge\n"
    challenge = head + defs + "\n\n" + "\n\n".join(
        signature(proofs, t) + " := by\n  sorry" for t in TARGETS) + end
    solution = head + defs + "\n\n" + proofs + end
    audit = "import CycleCF.Main\nimport CycleCF.Solution\n\n" + "\n".join(
        f"#print axioms {ns}.{t}" for t in TARGETS for ns in ["CycleCF", "CycleCFChallenge"]) + "\n"
    comparator = {"challenge_module": "CycleCF.Challenge", "solution_module": "CycleCF.Solution",
                  "theorem_names": ["CycleCFChallenge." + t for t in TARGETS],
                  "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    return {"lean/palomar/CycleCF/Challenge.lean": challenge,
            "lean/palomar/CycleCF/Solution.lean": solution,
            "lean/scripts/Audit.lean": audit,
            "lean/palomar/CycleCF/comparator.json": json.dumps(comparator, indent=2) + "\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for rel, text in products().items():
        p = ROOT / rel
        if args.check:
            assert p.read_text() == text, rel
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
    print(f"{len(TARGETS)} independent targets and full proof copies " + ("checked" if args.check else "generated"))
