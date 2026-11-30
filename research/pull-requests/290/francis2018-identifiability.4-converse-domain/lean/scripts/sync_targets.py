#!/usr/bin/env python3
"""Generate/check independent Challenge and matching Solution from canonical source."""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CANONICAL = ROOT / "ConverseDomain" / "Defs.lean"
MAIN = ROOT / "ConverseDomain" / "Main.lean"
DEST = ROOT / "palomar" / "ConverseDomain"
NAMES = ["valid_choice_exists", "choice_with_value", "all_choices_keep_iff",
         "avoiding_choice_exists", "all_choices_have_child_iff", "all_switchings_domain_iff",
         "tail_law_equiv", "word_law_equiv"]
ARGS = ["P root hP", "P root v w hP hw", "P root u v hroot hP hu",
        "P root u hP hnot", "P root u hroot hP", "P root hroot hP",
        "e T E T' E' hT hE w s", "e π T E π' T' E' hπ hT hE w"]


def outputs():
    defs = CANONICAL.read_text().replace("namespace ConverseDomain", "namespace ConverseDomainChallenge").replace(
        "end ConverseDomain", "end ConverseDomainChallenge")
    body = MAIN.read_text()
    challenge = defs + "\nnamespace ConverseDomainChallenge\nopen scoped BigOperators\n"
    solution = defs.replace("import Mathlib", "import ConverseDomain.Main", 1) + "\nnamespace ConverseDomainChallenge\nopen scoped BigOperators\n"
    vs = "variable {V S S' A : Type*} [DecidableEq V] [Fintype S] [Fintype S']\n\n"
    challenge += vs
    solution += vs
    for name, args in zip(NAMES, ARGS):
        m = re.search(r"^theorem " + re.escape(name) + r"\b([\s\S]*?) := by", body, re.M)
        if not m:
            raise ValueError(name)
        header = m.group(0).removesuffix(" := by")
        challenge += header + " := by\n  sorry\n\n"
        solution += header + f" := by\n  exact ConverseDomain.{name} {args}\n\n"
    challenge += "end ConverseDomainChallenge\n"
    solution += "end ConverseDomainChallenge\n"
    config = {"challenge_module": "ConverseDomain.Challenge",
              "solution_module": "ConverseDomain.Solution",
              "theorem_names": ["ConverseDomainChallenge." + x for x in NAMES],
              "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, content in outputs().items():
        p = DEST / name
        if args.check:
            assert p.read_text() == content, f"stale: {p}"
        else:
            p.write_text(content)
    print("8 target headers and canonical definitions match; no Lean execution performed")


if __name__ == "__main__":
    main()
