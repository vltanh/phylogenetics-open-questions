#!/usr/bin/env python3
"""Generate or check independent Palomar statements and matching proof wrappers.

The Challenge imports only Mathlib. Its definitions are verbatim copies from
the substantive library, and every target interface is copied from a proved
library declaration. Deliberate Challenge holes are the only admitted proofs.
Use Lake for elaboration and Comparator for proof comparison.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS = [
    ("Automaton", "automaton_correct"),
    ("Automaton", "gap_transparent"),
    ("Automaton", "column_memory_card"),
    ("Automaton", "column_type_card"),
    ("Dynamic", "grouped_correct"),
    ("Orders", "mem_labelOrders_full_iff"),
    ("Orders", "grouped_eq_sum_permutations"),
    ("Orders", "finishOrder_column_apply"),
    ("Orders", "permuted_row_spec"),
    ("Orders", "grouped_stratified_total"),
    ("Orders", "stratified_permutations_card"),
    ("Dynamic", "state_box_card"),
    ("Complexity", "tagged_column_type_card"),
    ("Complexity", "candidate_transition_card"),
    ("Rank", "rank_card_bound"),
    ("Rank", "upperRank_positive"),
    ("Rank", "stratified_likelihood_invariant"),
    ("Randomization", "exact_group_probability_bound"),
    ("Randomization", "plus_one_rank_formula"),
    ("Randomization", "monte_carlo_probability_bound"),
    ("Graph", "arcRow_h_iff"),
    ("Graph", "arcRow_d_iff"),
    ("Graph", "encoded_hit_iff"),
    ("Graph", "motifScore_eq"),
    ("Graph", "motifScore_le"),
    ("Graph", "maximal_score_iff"),
    ("Graph", "tailCount_eq_hamiltonian"),
]
BEGIN = "/- BEGIN CHALLENGE DEFINITIONS -/"
END = "/- END CHALLENGE DEFINITIONS -/"


def definition_blocks() -> str:
    base = (ROOT / "HDPermutation/Defs.lean").read_text()
    start = base.index("namespace HDPermutation\n") + len("namespace HDPermutation\n")
    end = base.rindex("end HDPermutation")
    parts = [base[start:end].strip()]
    for module in ("Orders", "Randomization"):
        source = (ROOT / f"HDPermutation/{module}.lean").read_text()
        if source.count(BEGIN) != 1 or source.count(END) != 1:
            raise ValueError(f"{module}: expected one marked pure-definition block")
        block = source.split(BEGIN, 1)[1].split(END, 1)[0].strip()
        if re.search(r"\b(theorem|lemma|axiom|sorry|admit)\b", block):
            raise ValueError(f"{module}: definition block contains a theorem or admission")
        parts.append(block)
    return "\n\n".join(parts)


def theorem_header(module: str, name: str) -> str:
    source = (ROOT / f"HDPermutation/{module}.lean").read_text()
    matches = list(re.finditer(r"(?m)^theorem " + re.escape(name) + r"\b", source))
    if len(matches) != 1:
        raise ValueError(f"{module}.{name}: expected one theorem")
    start = matches[0].start()
    finish = source.index(":= by", start)
    return source[start:finish].rstrip()


def expected_files() -> dict[str, str]:
    prefix = "module\n\npublic import {import_name}\n\n@[expose] public section\n\n"
    challenge = prefix.format(import_name="Mathlib")
    challenge += "/-! Independent statements for conditional motif tests. -/\n\n"
    challenge += "noncomputable section\n\nopen scoped Classical\n\nnamespace HDPermutation\n\n" + definition_blocks()
    challenge += "\n\nend HDPermutation\n\n"
    statement_prefix = ("namespace HDPermutationChallenge\n\nopen HDPermutation\n"
                        "open scoped BigOperators\n\n")
    challenge += statement_prefix
    solution = prefix.format(import_name="HDPermutation.Main")
    solution += "/-! Proofs of the registered motif test statements. -/\n\n"
    solution += "noncomputable section\n\nopen scoped Classical\n\n" + statement_prefix
    audit = "import HDPermutation.Main\n\n"
    for module, name in TARGETS:
        header = theorem_header(module, name)
        challenge += f"-- Source: HDPermutation/{module}.lean\n{header} := by\n  sorry\n\n"
        solution += (f"-- Source: HDPermutation/{module}.lean\n{header} := by\n"
                     f"  apply HDPermutation.{name} <;> assumption\n\n")
        audit += f"#print axioms HDPermutation.{name}\n"
    challenge += "end HDPermutationChallenge\n"
    solution += "end HDPermutationChallenge\n"
    comparator = {
        "challenge_module": "HDPermutation.Challenge",
        "solution_module": "HDPermutation.Solution",
        "theorem_names": [f"HDPermutationChallenge.{name}" for _, name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        "palomar/HDPermutation/Challenge.lean": challenge,
        "palomar/HDPermutation/Solution.lean": solution,
        "palomar/HDPermutation/comparator.json": json.dumps(comparator, indent=2) + "\n",
        "scripts/Audit.lean": audit,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    mismatches = []
    for relative, expected in expected_files().items():
        path = ROOT / relative
        if args.check:
            if not path.exists() or path.read_text() != expected:
                mismatches.append(relative)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    if mismatches:
        raise SystemExit("Out of sync: " + ", ".join(mismatches))
    print(json.dumps({"status": "matched" if args.check else "generated",
                      "targets": len(TARGETS), "independent_challenge": True,
                      "check": "source synchronization"}))


if __name__ == "__main__":
    main()
