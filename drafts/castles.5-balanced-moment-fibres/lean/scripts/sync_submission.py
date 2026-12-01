#!/usr/bin/env python3
"""Build/check independent Mathlib-only copies; no Lean invocation is made."""
import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
NAMESPACE = "BalancedMoments"
TARGETS = [
    "difference_identity", "published_internal_formula", "published_terminal_formula",
    "recovered_survival", "recovered_ratio_bounds", "same_means_iff",
    "reconstruct_means", "reconstruct_self", "complete_positive_fibre",
    "fibre_coordinate_unique", "open_fibre_interval", "every_positive_point_ambiguous",
    "swapped_valid", "swapped_same_means", "positive_length_counterexample",
    "moment_determined_iff", "cross_cherry_path", "cross_cherry_basis", "no_internal_inverse",
]


def body(path):
    text = path.read_text()
    text = re.sub(r"^(?:public )?import .*\n", "", text, flags=re.M)
    text = text.removeprefix("module\n")
    text = text.replace("namespace BalancedMoments\n", "")
    text = text.removesuffix("end BalancedMoments\n")
    text = re.sub(r"^(?:@\[expose\] public )?noncomputable section\n", "", text, flags=re.M)
    text = re.sub(r"\nend\s*\Z", "\n", text)
    return text.strip()


def generate():
    defs = body(LEAN / NAMESPACE / "Defs.lean")
    proofs = "\n\n".join(body(LEAN / NAMESPACE / f) for f in ("Fibres.lean", "Lengths.lean"))
    statements = []
    for name in TARGETS:
        match = re.search(r"^theorem " + re.escape(name) + r"\b.*?(?= := by\n)", proofs, re.M | re.S)
        if match is None:
            raise ValueError("target header missing: " + name)
        statements.append(match.group() + " := by\n  sorry")
    prefix = "module\npublic import Mathlib\n\n@[expose] public noncomputable section\nopen Filter Topology\nnamespace BalancedMomentsChallenge\n\n"
    suffix = "\n\nend BalancedMomentsChallenge\n"
    return {
        "Solution.lean": prefix + defs + "\n\n" + proofs + suffix,
        "Challenge.lean": prefix + defs + "\n\n" + "\n\n".join(statements) + suffix,
        "comparator.json": json.dumps({
            "challenge_module": "BalancedMoments.Challenge",
            "solution_module": "BalancedMoments.Solution",
            "theorem_names": ["BalancedMomentsChallenge." + n for n in TARGETS],
            "definition_names": [],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "enable_nanoda": True,
        }, indent=2) + "\n",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    folder = LEAN / "palomar" / NAMESPACE
    folder.mkdir(parents=True, exist_ok=True)
    for name, text in generate().items():
        if args.check:
            assert (folder / name).read_text() == text, "stale independent copy: " + name
        else:
            (folder / name).write_text(text)
    for f in (LEAN / NAMESPACE).glob("*.lean"):
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", f.read_text()), f
    solution = (folder / "Solution.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", solution)
    assert solution.count("import ") == 1 and solution.startswith("module\npublic import Mathlib\n")
    print(f"{len(TARGETS)} target headers and all shared definitions/proofs synchronized; source scan passed")


if __name__ == "__main__":
    main()
