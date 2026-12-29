#!/usr/bin/env python3
"""Copy the standalone mathematical definitions into the Palomar Challenge."""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "UniversalMinimum"
PALOMAR = ROOT / "palomar" / "UniversalMinimum"
STATEMENTS = (
    (
        "/-- The embedding predicate expresses a literal restriction up to daughter exchanges. -/",
        "theorem embedding_iff_restriction (S H : Tree) :\n"
        "    Emb S H ↔ ∃ (use : Leaf H → Bool) (T : Tree), restrict H use = some T ∧ SameShape S T",
        "UniversalMinimum.embedding_iff_restriction S H",
    ),
    (
        "/-- At every positive order there is an explicit subquadratic universal host. -/",
        "theorem power_bound (n : ℕ) (hn : 0 < n) :\n"
        "    ∃ H : Tree, Universal n H ∧ (leaves H:ℝ) ≤ (n:ℝ)^(947/500:ℝ)",
        "UniversalMinimum.power_bound n hn",
    ),
    (
        "/-- The order-fourteen minimum is 34 and 36 leaves suffice at order fifteen. -/",
        "theorem finite_results : minimum 14 = 34 ∧ minimum 15 ≤ 36",
        "UniversalMinimum.finite_results",
    ),
)
HEADER = """module

public import Mathlib

/-! # Minimum universal rooted binary tree shapes

A tree is rooted, binary and unlabelled. The two arguments of a constructor
are only names for its daughters. The relation `Emb` allows exchanges at
every branching vertex and suppresses paths passing through one daughter.

The compared theorems record the semantics of restrictions, the subquadratic
bound from a threshold construction on rooted spines, the order-fourteen
minimum and an upper bound at order fifteen.
-/

@[expose] public section

namespace UniversalMinimum
"""


def shared_definitions():
    source = (LIB / "Defs.lean").read_text()
    lo = source.index("\ninductive Tree") + 1
    hi = source.index("\n/-- A dyadic list", lo) + 1
    return source[lo:hi].strip()


def texts():
    challenge = HEADER + "\n" + shared_definitions()
    challenge += "\n\nend UniversalMinimum\n\nnamespace UniversalMinimumChallenge\n\nopen UniversalMinimum\n\n"
    solution = ("module\n\npublic import UniversalMinimum.Bounds\n"
                "public import UniversalMinimum.OrderFourteen\npublic import UniversalMinimum.Restriction\n\n@[expose] public section\n\n"
                "namespace UniversalMinimumChallenge\n\nopen UniversalMinimum\n\n")
    for doc, statement, proof in STATEMENTS:
        challenge += f"{doc}\n{statement} := by\n  sorry\n\n"
        solution += f"{doc}\n{statement} := by\n  exact {proof}\n\n"
    ending = "end UniversalMinimumChallenge\n"
    return {"Challenge.lean": challenge + ending, "Solution.lean": solution + ending}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, expected in texts().items():
        path = PALOMAR / name
        if args.check:
            if path.read_text() != expected:
                raise SystemExit(f"{name} is out of sync")
        else:
            path.write_text(expected)


if __name__ == "__main__":
    main()
