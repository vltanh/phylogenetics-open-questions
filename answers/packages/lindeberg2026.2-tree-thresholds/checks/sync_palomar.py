"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "TreeThresholds"
directory = root / "palomar" / library
namespace = "TreeThresholdsDraft"
targets = {
    "residual_tests": "i μ h",
    "tuple_profile": "i hc hr",
    "unique_iff_least": "G p v",
    "local_criterion": "G i",
    "class_criterion": "i N",
    "family_criterion": "i N",
    "spectrum_criterion": "i N",
    "spectrum_bound": "N",
    "complete_query": "N U μ s",
    "simulation_primitive": "",
    "delayed_iff": "e",
    "no_uniform_test": "",
    "no_computable_bound": "",
    "bounded_projection": "i k G root bound r",
    "build_network": "i μ k a top",
    "branch_criterion": "i k",
    "table_criterion": "i μ k",
    "limited_criterion": "i k",
    "canonical_cover": "i hc",
    "independent_covers": "i μ k",
    "binary_size": "i h",
    "binary_criterion": "i",
    "binary_static": "i",
    "pair_table": "i μ a all",
    "binary_pairs": "i all",
    "binary_lower": "i μ a all m h",
    "binary_optimum": "i μ a all t",
    "quadratic_bound": "i all",
    "sharp_binary": "n hn",
    "lca_comparisons": "T d i k",
    "thresholds_equivalent_to_distances": "i h",
    "tree_equivalent_to_distances": "i h",
    "nonrecursive_tree_criterion": "i",
    "final_round": "i h",
    "saturation_decides": "i h",
    "least_threshold_model": "i h feasible",
    "greatest_bounded_ultrametric": "i h feasible",
    "tree_by_saturation": "i",
    "tree_graph_iff": "i",
    "saturation_trees": "i",
    "lower_greatest": "i h k d hg lower hk",
    "minimum_height_from_greatest": "i h m d hg lower attained",
    "height_rank": "i t ht",
    "singleton_height": "t h",
    "one_pass": "i h many ok",
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
assert set(re.findall(r"^theorem (\w+)", source, re.M)) == targets.keys()
heads = {}
for n in targets:
    found = re.findall(r"^theorem (" + n + r"\b[\s\S]*?)\s:= by\n", source, re.M)
    assert len(found) == 1 and "theorem " not in found[0], n
    heads[n] = "theorem " + found[0] + " := by\n  "
for p in files:
    text = p.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), p
    if p.stem == "Model" or p.stem.endswith("Defs"):
        assert not re.search(r"^(?:lemma|theorem)\s", text, re.M), p
        assert all(n in {"Mathlib", library + ".Model"} or n.endswith("Defs")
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
    '("' + n + '", ``' + namespace + ".Proof." + n + ")" for n in targets) + "]")
audit = audit.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
    "``" + n for n in config["theorem_names"]) + "]")


def context(n):
    if n in {"simulation_primitive", "delayed_iff", "no_uniform_test", "no_computable_bound", "sharp_binary"}:
        return ""
    if n == "unique_iff_least":
        return "variable {X V : Type*}"
    if n in {"residual_tests", "lower_greatest"}:
        return "variable {X : Type*} [DecidableEq X]"
    if n in {"thresholds_equivalent_to_distances", "least_threshold_model",
             "greatest_bounded_ultrametric", "nonrecursive_tree_criterion",
             "tree_equivalent_to_distances", "minimum_height_from_greatest"}:
        return "variable {X : Type*}"
    ctx = "variable {X : Type u} [Fintype X] [DecidableEq X]"
    if n in {"local_criterion", "class_criterion", "bounded_projection"}:
        ctx += " {V : Type*}"
    if n in {"canonical_cover", "tree_by_saturation"}:
        ctx += " [Nonempty X]"
    return ctx


def wrappers(challenge):
    deps = (["HeightDefs", "ObstructionDefs", "PairDefs"] if challenge else
            ["Trees", "Heredity", "Intervals", "Unique", "Obstruction"])
    header = "module\n\n" + "\n".join("public import " + library + "." + d for d in deps)
    header += f"""

set_option autoImplicit false

@[expose] public section

namespace {namespace}
open Finset Proof

universe u
"""
    body = []
    current = None
    for n, args in targets.items():
        if context(n) != current:
            if current:
                body.append("end")
            current = context(n)
            if current:
                body.append("section\n" + current)
        proof = "sorry" if challenge else f"exact Proof.{n} {args}".rstrip()
        head = heads[n]
        if current == "variable {X : Type*}":
            head = head.replace("theorem " + n + " ", "theorem " + n +
                                " [Fintype X] [DecidableEq X] [Nonempty X]\n    ")
        body.append(head + proof)
    if current:
        body.append("end")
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
