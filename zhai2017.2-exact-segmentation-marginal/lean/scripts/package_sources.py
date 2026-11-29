#!/usr/bin/env python3
"""Generate/check independent statements and matching solution wrappers.

This is a static synchronization check, not a Lean build or kernel check.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Resummation", "mixture_factorization", "w"),
    ("Resummation", "mixture_empty_bounds", "w e hw hsum he0 he1"),
    ("Coding", "decode_encode", "xs"),
    ("Coding", "encode_decode", "c"),
    ("Coding", "raw_history_has_canonical", "xs hx"),
    ("Coding", "raw_history_unique_composition", "c d r s h"),
    ("Coding", "canonical_runs_injective", "xs"),
    ("Coding", "canonical_sum", "c r"),
    ("Resummation", "conditional_gaplaw", "rho e b i xs hx r ha"),
    ("Resummation", "hasSum_rawWeight", "rho e b i xs hx hr0 hr1 he0 he1"),
    ("Resummation", "marginal_empty", "rho e b hr0 hr1 he0 he1"),
    ("Resummation", "marginal_nonempty", "rho e b hn hr0 hr1 he0 he1"),
    ("DynamicProgramming", "visibleSum_zero", "b t i"),
    ("DynamicProgramming", "visibleSum_succ", "b t i n"),
    ("DynamicProgramming", "recurrence_unique", "b t f h0 hs"),
    ("DynamicProgramming", "marginal_dp", "rho e b n hr0 hr1 he0 he1"),
    ("DynamicProgramming", "visibleMoment_zero", "b t i"),
    ("DynamicProgramming", "visibleMoment_succ", "b t i n"),
    ("Resummation", "hasSum_gapPosterior", "hs0 hs1 k"),
    ("Resummation", "hasSum_gapCount", "hs0 hs1 k"),
    ("Resummation", "hasSum_empty_posterior_count", "hs0 hs1"),
    ("Resummation", "normalized_weights_sum", "w hw"),
    ("Resummation", "posterior_mean_ratio", "w f"),
    ("DynamicProgramming", "visible_first_moment_dp", "rho e b n"),
    ("Resummation", "total_blocks_mean", "p k s hs hp"),
    ("DynamicProgramming", "rho_one_nonempty", "e b n he0 he1"),
]


def desired_files():
    raw = (ROOT / "GeoPIPMarginal/Defs.lean").read_text()
    defs = raw.split("namespace GeoPIPMarginal\n", 1)[1].rsplit("end GeoPIPMarginal", 1)[0]
    prefix = "namespace GeoPIPMarginalChallenge\n\n-- BEGIN COPIED DEFINITIONS\n" + defs + "-- END COPIED DEFINITIONS\n\n"
    challenge = "import Mathlib\n\n" + prefix
    solution = "import GeoPIPMarginal.Main\n\n" + prefix
    for module, name, args in TARGETS:
        body = (ROOT / f"GeoPIPMarginal/{module}.lean").read_text()
        pattern = rf"^theorem {name}\b[\s\S]*?(?=\s*:=)"
        found = re.search(pattern, body, re.MULTILINE)
        if not found:
            raise RuntimeError(f"Missing declaration {name}")
        signature = found.group(0).rstrip()
        challenge += signature + " := by\n  sorry\n\n"
        solution += signature + f" := by\n  exact GeoPIPMarginal.{name} {args}\n\n"
    challenge += "end GeoPIPMarginalChallenge\n"
    solution += "end GeoPIPMarginalChallenge\n"
    folder = ROOT / "palomar/GeoPIPMarginal"
    comparator = {
        "challenge_module": "GeoPIPMarginal.Challenge",
        "solution_module": "GeoPIPMarginal.Solution",
        "theorem_names": ["GeoPIPMarginalChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import GeoPIPMarginal.Main\n\n" + "\n".join(
        "#print axioms GeoPIPMarginal." + name for _, name, _ in TARGETS) + "\n"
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
