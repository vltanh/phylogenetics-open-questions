"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "WholeGeneML"
directory = root / "palomar" / library
namespace = library
targets = {
    "merger_count": "F",
    "integral_depth": "T V k d F h t",
    "draw_value": "x i d c",
    "elevate": "x k d c z",
    "integrate": "d b t",
    "root_value": "x T k F",
    "edge_value": "x V B e k F t",
    "physical": "d x h",
    "route_value": "x i V B e F L M",
    "send_value": "d w x h i p V B e F H",
    "step_value": "N d w x h i V B e H",
    "topology_value": "N d w x h samples T",
    "whole_value": "c x h",
    "draw_depth": "i c d r h",
    "topology_depth": "N d s T",
    "joint_depth": "c",
    "retention": "C x y h ρ a b e",
    "rounding": "k x h",
    "global_grid": "C k",
    "log_grid": "C k",
    "box": "C l u x b",
    "exclusion": "c r l u y h x b v",
    "signal_counts": "C x f g",
    "gain_lower": "C x y h k",
    "ascent": "C x w h k",
    "strict_step": "c x w h k e",
    "pullback": "t σ x f g s",
    "all_counts": "t x i",
    "history_value": "h x t",
    "dated_value": "d x t",
    "corner_weights": "c t p h",
    "dated_corner": "d c t p h x g",
    "dated_fit": "d c p t b a δ h k",
    "dated_cost": "d t",
    "local_fit": "d c p t b a δ h k"
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
heads = {}
for n, body in re.findall(r"^theorem Proof\.(\w+)([\s\S]*?) := by\n", source, re.M):
    assert n not in heads and "theorem " not in body
    heads[n] = "theorem " + n + body + " := by\n  "
assert set(heads) == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", p.read_text()), p
definitions = {"Common", "Core", "Network", "Search", "Coalescent", "Learning", "Tape", "Dates"}
for stem in definitions:
    text = (root / library / (stem + ".lean")).read_text()
    assert not re.search(r"^(?:lemma|theorem)\s", text, re.M)
    assert all(n.startswith("Mathlib.") or n in {library + "." + x for x in definitions}
               for n in re.findall(r"^(?:public )?import (\S+)", text, re.M))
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
imports.append("import all " + library)
imports.append("import all " + config["solution_module"])
audit = audit.replace("__IMPORTS__", "\n".join(imports))
audit = audit.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
    '("' + n + '", ``' + namespace + ".Proof." + n + ")" for n in targets) + "]")
audit = audit.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
    "``" + n for n in config["theorem_names"]) + "]")


def wrappers(challenge):
    header = f"""module

public import {library}{'.Common' if challenge else ''}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open Finset
open scoped Classical
"""
    body = []
    for n, args in targets.items():
        proof = "sorry" if challenge else f"exact Proof.{n} {args}".rstrip()
        body.append(heads[n] + proof)
    return header + "\n" + "\n\n".join(body) + "\n\nend " + namespace + "\n"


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
