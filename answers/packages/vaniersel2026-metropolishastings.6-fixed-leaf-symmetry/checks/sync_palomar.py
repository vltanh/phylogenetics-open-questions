"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "FixedLeafSymmetry"
directory = root / "palomar" / library
namespace = "FixedLeafSymmetry"
targets = {
    "network_model": "G r",
    "folding": "",
    "parallel_bound": "n r",
    "growth": "n r",
    "weight_pos": "hn hr",
    "denominator_pos": "hn hr",
    "uniform_moved": "",
    "uniform_upper": "",
    "fixed_leaf_limit": "n hn",
    "fixed_leaf_conjecture_false": "n hn",
    "growing_leaves_limit": "r",
    "delete_bound": "n r",
    "crossed_bound": "n r",
    "rigid_comparison": "",
    "uniform_lower": "",
    "sharp_rate": "",
    "sampling_bias": "n r hw hp",
    "bias_rate": "",
    "multigraph_rate": "",
    "leading_counts": "n hn",
    "parent_order_divisibility": "G X r horders hfree",
    "order_divides": "h",
    "port_pairing_count": "n r autOrder hgroups hlabelled",
    "topology_bound": "n r",
    "permutation_family_count": "A k twoChains recover",
    "gadget_multiplicity_count": "m c hm",
    "gadget_family_count": "A B m c hm insert recover",
    "weighted_growth_step": "n r autA marksA autB marksB hposA hposB hinput houtput hmarks",
    "contractible_gadget_weight": "Wsmall Wlarge Wmarked m g hWlarge hg hmark",
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
named = re.findall(r"^theorem Proof\.(\w+)", source, re.M)
named += re.findall(r"^theorem (\w+)", (root / library / "Main.lean").read_text(), re.M)
assert set(named) == targets.keys()
heads = {}
for n in targets:
    found = re.findall(r"^theorem (?:Proof\.)?(" + n + r"\b[\s\S]*?)\s:=", source, re.M)
    assert len(found) == 1 and "theorem " not in found[0], n
    heads[n] = "theorem " + found[0] + " := by\n  "
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", p.read_text()), p
definitions = (root / library / "Defs.lean").read_text()
assert not re.search(r"^(?:lemma|theorem)\s", definitions, re.M)
assert all(n.startswith("Mathlib.") for n in
           re.findall(r"^(?:public )?import (\S+)", definitions, re.M))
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
    header = definitions if challenge else f"""module

public import {library}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open Finset Filter Topology

variable {{V : Type*}} {{A B : Type*}} {{n r : ℕ}}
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
