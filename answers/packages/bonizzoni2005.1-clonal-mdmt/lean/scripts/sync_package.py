#!/usr/bin/env python3
"""Copy definitions and exact theorem headers into independent Palomar files."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Paths", "normalize", "M", "Lemma 2.1: leaf normalization"),
    ("Paths", "leaf_path_bound", "h", "Lemma 2.2(a): binary path capacity"),
    ("Planning", "spine_plan", "hu ha bs T M", "Lemma 2.2(b): extraction from every placement"),
    ("Planning", "dp_lower", "P hh", "Lemma 3.1: recurrence lower bound"),
    ("Planning", "dp_attained", "T k", "Lemma 3.1: recurrence attainment"),
    ("Planning", "table_cells", "T p", "Proposition 3.3: table size"),
    ("Construction", "canonical_attains", "hn T", "Theorem 3.2: canonical attainment"),
    ("Construction", "mdmt_exact", "hn T", "Theorem 3.2: optimization over all species trees"),
    ("Perfect", "height_saturation", "hn T hp hh", "Corollary 3.4: arbitrary positive-weight shapes"),
    ("Perfect", "dp_perfect", "h k", "Theorem 4.1: clonal recurrence closed form"),
    ("Perfect", "optimum_perfect", "h p", "Theorem 4.1: two-parameter optimum"),
    ("LCA", "lca_exact", "hn T", "Theorem 4.2: exact LCA optimum"),
    ("LCA", "perfect_lca", "hn h", "Corollary 4.3: perfect LCA value"),
    ("LCA", "exponential_separation", "hn h hlen", "Corollary 4.3: separation at p=h"),
]


def outputs():
    definitions = (ROOT / "ClonalMDMT" / "Defs.lean").read_text()
    challenge = definitions + "\nnamespace ClonalMDMTChallenge\nopen ClonalMDMT\n\n"
    solution = "import ClonalMDMT.Main\n\nnamespace ClonalMDMTChallenge\nopen ClonalMDMT\n\n"
    for module, name, arguments, label in TARGETS:
        source = (ROOT / "ClonalMDMT" / f"{module}.lean").read_text()
        match = re.search(rf"(?m)^theorem {name}\b[\s\S]*? := by", source)
        if not match:
            raise ValueError(f"header not found: {module}.{name}")
        header = match.group(0)
        challenge += f"/-- {label}. -/\n{header}\n  sorry\n\n"
        solution += f"/-- {label}. -/\n{header}\n  exact ClonalMDMT.{name} {arguments}\n\n"
    challenge += "end ClonalMDMTChallenge\n"
    solution += "end ClonalMDMTChallenge\n"
    config = {"challenge_module": "ClonalMDMT.Challenge", "solution_module": "ClonalMDMT.Solution",
              "theorem_names": [f"ClonalMDMTChallenge.{t[1]}" for t in TARGETS],
              "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    destination = ROOT / "palomar" / "ClonalMDMT"
    for name, text in outputs().items():
        path = destination / name
        if args.check:
            if path.read_text() != text:
                raise SystemExit(f"out of sync: {name}")
        else:
            path.write_text(text)
    print(f"{'Checked' if args.check else 'Wrote'} canonical definitions and {len(TARGETS)} exact statement pairs")


if __name__ == "__main__":
    main()
