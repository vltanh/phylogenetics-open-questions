#!/usr/bin/env python3
"""Copy fixed definitions and theorem signatures into standalone modules.

Use --check to compare the generated files without writing.
"""
import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Algebra", "Recurrence", "Calculus", "Moments", "Main", "Rationality"]
TARGETS = [
    "joint_marginal", "joint_hasDerivAt", "sites_hasDerivAt", "joint_bracket", "sites_bracket",
    "moment_bounds", "tail_envelope_bound", "row_information_bounds",
    "joint_information_interval", "site_information_interval", "gain_identity", "certified_gain",
    "error_tends_to_zero", "baseline_interval", "three_row_formula", "three_strict_gain",
    "default_tilt_admissible", "exists_precision", "layer_state_bound", "table_state_bound",
    "rational_endpoints",
    "gain_decomposition", "gain_witness", "covariance_pair",
    "tilt_bound", "strict_from_tilt", "allele_witness",
]
NS = "CertifiedInformationChallenge"


def flattened():
    parts = ["import Mathlib\n\nnoncomputable section\nnamespace " + NS +
             "\nopen Finset Filter Topology\n"]
    for name in MODULES:
        text = (LEAN / "CertifiedInformation" / (name + ".lean")).read_text()
        text = re.sub(r"(?m)^import .*\n", "", text)
        text = re.sub(r"(?m)^noncomputable section\n", "", text)
        text = text.replace("namespace CertifiedInformation\n", "")
        text = text.replace("end CertifiedInformation\n", "")
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text)
        parts.append("\n/- Canonical module: " + name + ".lean -/\n" + text.strip() + "\n")
    parts.append("\nend " + NS + "\n")
    return "".join(parts)


def declarations(text):
    return list(re.finditer(r"(?m)^(?:theorem|def|abbrev|noncomputable def)\s+(\w+)", text))


def challenge_of(solution):
    commands = declarations(solution)
    chunks, start = [], 0
    for pos, command in enumerate(commands):
        if not command.group().startswith("theorem "):
            continue
        stop = commands[pos + 1].start() if pos + 1 < len(commands) else solution.rfind("\nend ")
        proof = solution.index(":=", command.end(), stop)
        chunks.append(solution[start:proof] + ":= by\n  sorry\n\n")
        start = stop
    chunks.append(solution[start:])
    return "".join(chunks)


def generated():
    solution = flattened()
    challenge = challenge_of(solution)
    defs = [m.group(1) for m in declarations(solution) if not m.group().startswith("theorem ")]
    assert defs == [m.group(1) for m in declarations(challenge) if not m.group().startswith("theorem ")]
    config = {
        "challenge_module": "CertifiedInformation.Challenge",
        "solution_module": "CertifiedInformation.Solution",
        "theorem_names": [NS + "." + t for t in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    target = LEAN / "palomar" / "CertifiedInformation"
    return {
        target / "Challenge.lean": challenge,
        target / "Solution.lean": solution,
        target / "comparator.json": json.dumps(config, indent=2) + "\n",
        LEAN / "scripts" / "Audit.lean": "import CertifiedInformation.Rationality\n\n" +
            "\n".join("#print axioms CertifiedInformation." + t for t in TARGETS) + "\n",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in generated().items():
        if args.check:
            assert path.read_text() == expected, f"stale generated file: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print("Standalone definitions and theorem statements match the library.")


if __name__ == "__main__":
    main()
