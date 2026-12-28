"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "ExplicitCover"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "shortest": "T ht S",
    "canonical_profile": "T ht o",
    "minimal_profile": "T ht S hs",
    "mixed_requests": "T ht F sets mode hf k",
    "coverable_iff_colorable": "T ht F hf k",
    "sparse_cover": "T ht F hf choose hchoose",
    "two_coloring_sparsification": "T ht F hf choose hchoose",
    "pair_matching": "T ht F hf hp k",
    "table_states": "T ht F hp m k z v d",
    "table": "T ht F hf hp m k",
    "boundary_table": "T ht F hf hp m k",
    "permute": "T F m k q s e h",
    "reserve": "T ht F hf hp m k",
    "double": "C S sub p loss range round k m d g f deg free space survival",
    "integral": "slots w pos allowed jobs space",
    "fan": "T ht x hx Y",
    "subdivided": "n E h",
    "survival_pairs": "n k E h",
    "references": "E h",
    "comb_target_size": "V E hg v hv",
    "comb_graph_reduction": "V E hg k",
    "perfect_target": "V E hg h hp v",
    "perfect_graph_reduction": "V E hg h k hp",
    "chain_labels": "k",
    "middle_sets": "k",
    "dart_color": "V E hg k",
    "middle_lower": "k hk",
    "triple_size": "n a l r",
    "triple_modes": "n k E hg mode",
    "triple_reduction": "n k E hg",
    "three": "n E hg",
    "certificate": "N F f m t k h",
    "entry_search": "N F f m t k",
    "verify": "N h F f d m t k C",
    "search": "N h F f d m t k",
    "play": "N h p e c",
    "general_certificate": "N F f m t k",
    "general_verify": "N F f m t k C",
    "general_search": "N F f m t k",
    "specialize": "N h F f d m t k",
    "drawing": "T ht W d F a h",
    "graph_rows": "T G b A M u S s t",
    "graph_tree": "T G b F a f h m t k",
    "graft": "B G x h b g ne F f d m t w k",
    "inside": "B G x h b g F f d t w k",
    "classes": "B H x h b g",
    "network": "n E hg B x b ne d",
    "diamond": "W",
    "normal_cases": "n E hg"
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
    '("' + n + '", ``' + library + ".Proof." + n + ")" for n in targets) + "]")
audit = audit.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
    "``" + n for n in config["theorem_names"]) + "]")


def wrappers(challenge):
    header = f"""module

public import {library}{'.Defs' if challenge else ''}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open ExplicitCover Finset ExplicitCover.Raw ExplicitCover.Tree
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
