"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "SparseHomoplasy"
directory = root / "palomar" / library
namespace = "SparseHomoplasyChallenge"
targets = {
    "clock_structure": "N t c fork",
    "literal_walk": "N h hh",
    "reverse_repeats": "N t c d hd x period walk",
    "clean_ambiguity": "",
    "clean_pattern": "N ac src short hn fork",
    "clean_sparse": "N H i g l ac src cl",
    "robust_merge": "D P v w a b hv hw sub few agree",
    "robust_step": "D P K sub few agree",
    "pair_unique": "D P K sub few agree none x p q test",
    "size_bound": "N t c b",
    "clean_topology": "N M t r c d b b'",
    "retained_witnesses": "N H S T e w loss",
    "common_clean_topology": "N M H J S T e source same cleanH cleanJ fewH fewJ wH wJ",
    "frequent_clean_panel": "N H S R e source clean few cover w",
    "native_frequent": "N M H J t r S T R e c d bn bm same cleanH cleanJ fewH fewJ cover wH wJ",
    "normal_child_fan": "N v acyclic normal",
    "certified_states": "N H i v g l p fan sparse",
    "full_fan_recovery": "N H i v g l p fan enough sparse",
    "same_realized": "N M H J g l f iso ac hw degree same sp sp'",
    "native_recovery": "N M H J t r S T e g l pos c d deg deg' same cleanH cleanJ excH excJ fewH fewJ wH wJ",
    "tree_ambiguity": "e positive",
    "sharp_witness_topology": "e positive",
    "sharp_alignment": "pos k",
    "sharp_fan": "pos"
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(
    p.read_text().split("namespace Proof\n", 1)[1].split("\nend Proof", 1)[0]
    for p in files if "namespace Proof\n" in p.read_text()
)
named = re.findall(r"^theorem (\w+)", source, re.M)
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
    '("' + n + '", ``' + library + ".Proof." + n + ")" for n in targets) + "]")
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
open SparseHomoplasy Finset Relation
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
