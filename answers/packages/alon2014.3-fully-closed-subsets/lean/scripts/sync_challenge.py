#!/usr/bin/env python3
"""Generate independent Challenge definitions and exact Solution signatures."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Support", "four_union_ge_five", "hA hB hne"),
    ("Support", "local_slack_iff_no_bad", ""),
    ("Support", "slack_implies_slim", "hQ hslack"),
    ("Support", "insert_slim", "hQ hslack hq hnew"),
    ("Support", "source_support_slack", "hQ hsep htf hRQ hRk"),
    ("Semantic", "displayed_same_support_unique", "hq hr hs"),
    ("Semantic", "new_support_completion", "background hX hQ hslack hq hqX hnew"),
    ("Semantic", "slack_closed", "background hX hQ hslack"),
    ("Semantic", "slack_all_subsets_closed", "background hX hQ hslack"),
    ("Semantic", "local_slack_closed", "background hX hQ hslack"),
    ("Semantic", "source_small_closed", "background hX hQ hsep htf"),
    ("Main", "bounded_step_stagnates", "hclosed hstep"),
    ("Main", "bounded_chain_stagnates", "hclosed hchain"),
    ("Main", "upgrade_source_witness", "background hX source"),
]


def main():
    package = ROOT / "palomar/ClosedQuartets"
    package.mkdir(parents=True, exist_ok=True)
    defs = (ROOT / "ClosedQuartets/Defs.lean").read_text()
    definitions = defs[defs.index("namespace ClosedQuartets\n"):]
    challenge = (
        "module\n\npublic import Mathlib\n\n"
        "/-! Independent challenge. Semantic targets explicitly take the published\n"
        "Grünewald theorem as a hypothesis. No custom axiom is declared. -/\n\n"
        "@[expose] public section\n\n"
        "-- BEGIN SHARED DEFINITIONS\n" + definitions +
        "-- END SHARED DEFINITIONS\n\nnamespace ClosedQuartetsChallenge\n\nopen ClosedQuartets\n\n"
    )
    solution = (
        "module\n\npublic import ClosedQuartets.Main\n\n"
        "@[expose] public section\n\nnamespace ClosedQuartetsChallenge\n\nopen ClosedQuartets\n\n"
    )
    for module, name, args in TARGETS:
        source = (ROOT / f"ClosedQuartets/{module}.lean").read_text()
        match = re.search(r"(?m)^theorem " + name + r"\b[\s\S]*? := by", source)
        assert match, name
        head = match.group()[:-len(" := by")]
        challenge += head + " := by\n  sorry\n\n"
        solution += head + f" := by\n  exact ClosedQuartets.{name} {args}\n\n"
    challenge += "end ClosedQuartetsChallenge\n"
    solution += "end ClosedQuartetsChallenge\n"
    (package / "Challenge.lean").write_text(challenge)
    (package / "Solution.lean").write_text(solution)
    config = {
        "challenge_module": "ClosedQuartets.Challenge",
        "solution_module": "ClosedQuartets.Solution",
        "theorem_names": ["ClosedQuartetsChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    (package / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
    audit = (
        "module\n\npublic import ClosedQuartets.Solution\n\n"
        "/-! Future axiom audit. Not executed in this source-reviewed, uncompiled draft.\n"
        "The explicit SlimCompatibilityTheorem parameter is a hypothesis, not an axiom;\n"
        "the audit cannot certify that external background theorem. -/\n\n"
    )
    audit += "\n".join("#print axioms ClosedQuartetsChallenge." + name for _, name, _ in TARGETS) + "\n"
    (ROOT / "scripts/Audit.lean").write_text(audit)


if __name__ == "__main__":
    main()
