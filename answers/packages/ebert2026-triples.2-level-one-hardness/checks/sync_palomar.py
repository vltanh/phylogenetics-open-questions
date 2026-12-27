"""Synchronize the independent statements, proof wrappers and all-module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "LevelOneTriples"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "level_one_reduction_correct": "n clauses h",
    "normal_one_reticulation_reduction_correct": "n clauses h",
    "bounded_tree_reduction_correct": "degree n clauses hd h",
    "encode_equivalence": "n clauses h",
    "ordered_forbiddens": "G n clauses h m hm hord",
    "decode_forbiddens": "G n clauses h c hc hf",
    "cactus_lca": "G X h hl x y hx hy",
    "one_reticulation_level_one": "G X h hr",
    "anchor_color": "G X O h hl hs hd ho h₁ h₂ h₃ hsd",
    "network_witness": "O c h",
    "cactus_reverse": "n clauses h G hg hl ha",
    "reduced_cactus_correct": "n clauses h",
    "reduced_normal_correct": "n clauses h",
    "tree_color": "G d hd O h ho apart exclude",
    "tree_witness": "degree hd O c h",
    "global_level": "G X k h hk",
    "forcing_lower": "G X O k ℓ hk h hl g",
    "k_color": "G k hk O h hl g",
    "k_witness": "k hk O c h",
    "fixed_level_reverse": "k n clauses hk h G hg hl ha",
    "fixed_level_normal": "k n clauses hk h",
    "fixed_level_correct": "k n clauses hk h",
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
heads = {}
for n in targets:
    found = re.findall(r"^theorem (" + n + r"\b[\s\S]*?)\s:= by\n", source, re.M)
    assert len(found) == 1 and "theorem " not in found[0], n
    heads[n] = "theorem " + found[0] + " := by\n  "
for p in files:
    text = p.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), p
    if p.stem.endswith("Defs"):
        assert not re.search(r"^(?:lemma|theorem)\s", text, re.M), p
        assert all(n == "Mathlib" or n.endswith("Defs")
                   for n in re.findall(r"^(?:public )?import (\S+)", text, re.M)), p
config = {
    "challenge_module": library + ".Challenge",
    "solution_module": library + ".Solution",
    "theorem_names": [namespace + "." + n for n in targets],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
audit = (root / "scripts" / "Audit.template.txt").read_text()
imports = ["import all " + library + "." + p.stem for p in files]
imports.append("import all " + config["solution_module"])
audit = audit.replace("__IMPORTS__", "\n".join(imports))
audit = audit.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
    '("' + n + '", ``' + library + "." + n + ")" for n in targets) + "]")
audit = audit.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
    "``" + n for n in config["theorem_names"]) + "]")


def wrappers(challenge):
    dep = "KLevelDefs" if challenge else "KMain"
    header = f"""module

public import {library}.{dep}

set_option autoImplicit false

@[expose] public section

open LevelOneTriples Finset

namespace {namespace}

"""
    body = "\n\n".join(heads[n] + ("sorry" if challenge else
                           f"exact {library}.{n} {args}") for n, args in targets.items())
    return header + body + "\n\nend " + namespace + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    for path, content in {
        directory / "Challenge.lean": wrappers(True),
        directory / "Solution.lean": wrappers(False),
        directory / "comparator.json": json.dumps(config, indent=2) + "\n",
        root / "scripts" / "Audit.lean": audit,
    }.items():
        if opts.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
