#!/usr/bin/env python3
"""Generate and check the independent statements and standalone proof replay.

This is a static synchronization check, not a Lean build or kernel check.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Resummation", "mixture_factorization"),
    ("Resummation", "mixture_empty_bounds"),
    ("Coding", "decode_encode"),
    ("Coding", "encode_decode"),
    ("Coding", "raw_history_has_canonical"),
    ("Coding", "raw_history_unique_composition"),
    ("Coding", "canonical_runs_injective"),
    ("Coding", "canonical_sum"),
    ("Resummation", "conditional_gaplaw"),
    ("Resummation", "hasSum_rawWeight"),
    ("Resummation", "marginal_empty"),
    ("Resummation", "marginal_nonempty"),
    ("DynamicProgramming", "visibleSum_zero"),
    ("DynamicProgramming", "visibleSum_succ"),
    ("DynamicProgramming", "recurrence_unique"),
    ("DynamicProgramming", "marginal_dp"),
    ("DynamicProgramming", "visibleMoment_zero"),
    ("DynamicProgramming", "visibleMoment_succ"),
    ("Resummation", "hasSum_gapPosterior"),
    ("Resummation", "hasSum_gapCount"),
    ("Resummation", "hasSum_empty_posterior_count"),
    ("Resummation", "normalized_weights_sum"),
    ("Resummation", "posterior_mean_ratio"),
    ("DynamicProgramming", "visible_first_moment_dp"),
    ("Resummation", "total_blocks_mean"),
    ("DynamicProgramming", "rho_one_nonempty"),
]


def module_body(name):
    raw = (ROOT / f"GeoPIPMarginal/{name}.lean").read_text()
    return raw.split("namespace GeoPIPMarginal\n", 1)[1].rsplit("end GeoPIPMarginal", 1)[0]


def desired_files():
    defs = module_body("Defs")
    prefix = "namespace GeoPIPMarginalChallenge\n\n-- BEGIN COPIED DEFINITIONS\n" + defs + "-- END COPIED DEFINITIONS\n\n"
    challenge = "import Mathlib\n\n" + prefix
    modules = ("Coding", "Resummation", "DynamicProgramming")
    proofs = "\n".join(module_body(module) for module in modules)
    solution = "import Mathlib\n\n" + prefix + proofs
    for module, name in TARGETS:
        body = module_body(module)
        pattern = rf"^theorem {re.escape(name)}\b[\s\S]*?(?=\s*:=)"
        found = re.search(pattern, body, re.MULTILINE)
        if not found:
            raise RuntimeError(f"Missing declaration {name}")
        signature = found.group(0).rstrip()
        challenge += signature + " := by\n  sorry\n\n"
    challenge += "end GeoPIPMarginalChallenge\n"
    solution += "end GeoPIPMarginalChallenge\n"
    folder = ROOT / "palomar/GeoPIPMarginal"
    comparator = {
        "challenge_module": "GeoPIPMarginal.Challenge",
        "solution_module": "GeoPIPMarginal.Solution",
        "theorem_names": ["GeoPIPMarginalChallenge." + name for _, name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import GeoPIPMarginal.Main\n\n" + "\n".join(
        "#print axioms GeoPIPMarginal." + name for _, name in TARGETS) + "\n"
    return {
        folder / "Challenge.lean": challenge,
        folder / "Solution.lean": solution,
        folder / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, text in desired_files().items():
        if args.check:
            assert path.read_text() == text, f"Out-of-sync file: {path}"
        else:
            path.write_text(text)
    for path in (ROOT / "GeoPIPMarginal").glob("*.lean"):
        source = re.sub(r"/\-[\s\S]*?\-/", "", path.read_text())
        source = re.sub(r"--[^\n]*", "", source)
        assert not re.search(r"\b(sorry|admit|axiom)\b", source), path
    print(f"Static source synchronization passed: {len(TARGETS)} targets; no proof-development holes.")


if __name__ == "__main__":
    main()
