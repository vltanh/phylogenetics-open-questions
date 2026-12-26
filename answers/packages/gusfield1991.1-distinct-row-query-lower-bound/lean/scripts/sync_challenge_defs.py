#!/usr/bin/env python3
"""Regenerate, or compare, standalone challenge definitions and exact theorem types."""
from pathlib import Path
import argparse

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
names = ["rooted_query_lower_bound", "unrooted_query_lower_bound",
         "rooted_randomized_lower_bound", "unrooted_randomized_lower_bound"]
defs = (root / "DistinctRows/Defs.lean").read_text()
randomized = (root / "DistinctRows/Randomized.lean").read_text()
random_defs = "noncomputable section\n\n" + randomized.split("namespace DistinctRows\n\n", 1)[1].split(
    "theorem error_query_tradeoff", 1)[0] + "end\n\n"
standalone = defs.rsplit("end DistinctRows", 1)[0] + random_defs + "end DistinctRows\n"
standalone = standalone.replace("public import Mathlib.Tactic.Tauto",
    "public import Mathlib.Tactic.Tauto\npublic import Mathlib.Data.Real.Basic\n"
    "public import Mathlib.Algebra.BigOperators.Field")
main = (root / "DistinctRows/Main.lean").read_text()
headers = ["theorem " + name + main.split("theorem " + name, 1)[1].split(":= by", 1)[0]
           for name in names]
challenge = standalone + "\nnamespace DistinctRowsChallenge\n\nopen DistinctRows\n\n"
for header in headers:
    challenge += header + ":= by\n  sorry\n\n"
challenge += "end DistinctRowsChallenge\n"
solution = ("module\n\npublic import DistinctRows.Main\n\n@[expose] public section\n\n"
            "namespace DistinctRowsChallenge\n\nopen DistinctRows\n\n")
for name, header in zip(names, headers):
    arguments = "hn hm t ht" if "randomized" not in name else "hn hm w trees hw hs ε hcorrect"
    solution += header + ":= by\n  exact DistinctRows." + name + " " + arguments + "\n\n"
solution += "end DistinctRowsChallenge\n"
for name, contents in [("Challenge", challenge), ("Solution", solution)]:
    path = root / "palomar/DistinctRows" / (name + ".lean")
    if args.check:
        assert path.read_text() == contents, f"{path}: definitions or statement types differ"
    else:
        path.write_text(contents)
print("PASS: standalone definitions and the four theorem types agree exactly")
