#!/usr/bin/env python3
"""Synchronize independent Challenge signatures and Solution wrappers; no Lean execution."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
NS = "CollisionRegularization"
TARGETS = {
    "Channels": ["push_isLaw", "channel_contraction", "mixture_contraction"],
    "Noise": ["noise_isKernel", "noise_h2_exact", "regularize_angle_bound", "regularize_zero",
              "regularize_contraction", "regularize_floor", "regularize_positive"],
    "LeafModel": ["regularize_leafLaw", "regularize_rates_valid", "regularize_preserves_leafModel"],
    "Paths": ["regularize_path_certificate", "certificate_total", "middle_probability_floor",
              "bridge_positive", "reverse_bridge_positive", "middle_continuous",
              "left_continuous", "right_continuous", "certificate_error"],
    "Main": ["three_pieces_preserve_model"],
}

def signatures():
    found = []
    for module, names in TARGETS.items():
        source = (ROOT / NS / f"{module}.lean").read_text()
        for name in names:
            match = re.search(r"(?m)^theorem " + name + r"\b([\s\S]*?) :=", source)
            if not match:
                raise RuntimeError(f"Missing declaration {module}.{name}")
            found.append((name, "theorem " + name + match.group(1)))
    return found

def outputs():
    defs = (ROOT / NS / "Defs.lean").read_text()
    defs_body = defs.split("namespace " + NS, 1)[1].rsplit("end " + NS, 1)[0]
    header = (f"\nnamespace {NS}Challenge\n\nopen scoped BigOperators\n"
              "open Finset\nvariable {A B : Type*} [finA : Fintype A] [finB : Fintype B]\n\n")
    sigs = signatures()
    challenge = ("import Mathlib\n\n/-! Independent statements: proof holes are intentional\n"
                 "Challenge goals, never used by the implementation or Solution. -/\n" +
                 f"namespace {NS}\n" + defs_body + f"\nend {NS}\nnamespace {NS}Challenge\nopen {NS}\n" +
                 "\nopen Finset\nvariable {A B : Type*} [finA : Fintype A] [finB : Fintype B]\n\n" +
                 "\n\n".join(sig + " := by\n  sorry" for _, sig in sigs) +
                 f"\n\nend {NS}Challenge\n")
    # The wrappers infer parameters from exactly matching goal signatures.
    # Their remaining explicit hypotheses are matched from the local context.
    solution = (f"import {NS}.Main\n" + header + f"open {NS}\n\n" +
                "\n\n".join(sig + f" := by\n  apply {NS}.{name} <;> assumption"
                             for name, sig in sigs) + f"\n\nend {NS}Challenge\n")
    comparator = {
        "challenge_module": f"{NS}.Challenge",
        "solution_module": f"{NS}.Solution",
        "theorem_names": [f"{NS}Challenge.{name}" for name, _ in sigs],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = f"import {NS}.Main\n\n" + "\n".join(
        f"#print axioms {NS}.{name}" for name, _ in sigs) + "\n"
    dest = ROOT / "palomar" / NS
    return {dest / "Challenge.lean": challenge, dest / "Solution.lean": solution,
            dest / "comparator.json": json.dumps(comparator, indent=2) + "\n",
            ROOT / "scripts" / "Audit.lean": audit}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    for path, text in outputs().items():
        if check:
            assert path.read_text() == text, f"Stale generated file: {path}"
        else:
            path.write_text(text)
    print(f"{'Checked' if check else 'Generated'} {len(signatures())} exact signatures and shared definitions")

if __name__ == "__main__":
    main()
