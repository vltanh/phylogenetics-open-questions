"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "FullTreeClosure"
directory = root / "palomar" / library
namespace = "FullTreeClosureDraft"
targets = {
    "least_iff_unique": "G p v",
    "profile_network": "P",
    "profile_shallow": "P h",
    "network_recognition": "F",
    "classical_iff_plus": "A h p q",
    "represents_iff": "F A hf",
    "masks_iff": "P A hr",
    "column_bound": "P A q D h hq sub incoming close",
    "wide_label_requires_nontrivial_incoming": "h arcs q hc hq hwide",
    "closure_from_full_masks": "h arcs hr hs hm",
    "forced_comparisons": "D A h",
    "decode_circuit": "D A h",
    "encode_circuit": "D S h",
    "circuit_shallow": "D",
    "circuit_antisymm": "D p q k t",
    "circuit_disjoint": "D p q k t hp hq ne",
    "cover_lower": "G A h",
    "cover_upper": "G B h",
    "cubic_reduction": "G k",
    "full_cubic": "G k",
    "cover_gap": "G B h m",
    "circuit_approx": "D",
    "cubic_approx": "G",
    "full_tree_generator_lower_bound": "h arcs hc",
    "full_tree_generator_exists": "h",
    "tree_minimum": "h",
    "rooted_tree_minimum": "G h",
    "pair_cluster_generator_lower_bound": "rootPair hn hp arcs hc",
    "pair_cluster_generator_exists": "rootPair hn hp",
    "pair_minimum": "rootPair hn hp",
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
    if n == "least_iff_unique":
        return "variable {X V : Type*}"
    if n == "full_cubic":
        return ""
    if n in {"masks_iff", "column_bound"}:
        return "variable {X : Type*} [DecidableEq X]"
    if n in {"forced_comparisons", "decode_circuit", "encode_circuit", "circuit_shallow"}:
        return "variable {N : Type*} [DecidableEq N] [Fintype N]"
    if n in {"cover_lower", "cover_upper", "cubic_reduction", "cover_gap",
             "circuit_antisymm", "circuit_disjoint", "circuit_approx", "cubic_approx"}:
        return "variable {V : Type*} [DecidableEq V] [Fintype V]"
    if n in {"profile_network", "profile_shallow", "network_recognition",
             "classical_iff_plus", "represents_iff"}:
        ctx = "variable {X : Type*} [DecidableEq X] [Fintype X]"
        if n in {"classical_iff_plus", "represents_iff"}:
            ctx += " [Nonempty X]"
        return ctx
    ctx = "variable {X : Type*} [Fintype X] [DecidableEq X]"
    if n == "rooted_tree_minimum":
        ctx += " {V : Type*}"
    return ctx


def wrappers(challenge):
    deps = (["TreeDefs", "CubicDefs"] if challenge else ["RootedTree", "Pair", "Gap"])
    header = "module\n\n" + "\n".join("public import " + library + "." + d for d in deps)
    header += f"""

set_option autoImplicit false

@[expose] public section

namespace {namespace}
open Finset FullTreeClosureDraft.Circuit FullTreeClosureDraft.Cubic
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
        head = heads[n].replace("(_hn :", "(hn :")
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
