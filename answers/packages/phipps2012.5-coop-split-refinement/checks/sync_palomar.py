"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "CoopSplitRefinement"
directory = root / "palomar" / library
namespace = library
targets = {
    "path_lower_bound": "G w bits hb hp",
    "subdivision_distance": "G base hbase orders ho w x y hx hy c",
    "subdivision_cut": "G base hbase orders ho s x y hx hy",
    "subdivision_attach": "G base hbase orders ho s v h",
    "extend_bits": "G base hbase orders ho B hb",
    "minimal_cuts": "G B hb X w hw dist minimal base hbase hX orders ho s",
    "essential_minimal": "G B hb X w he H hH hd",
    "cascade": "",
    "pruning": "",
    "perimeter": "w hw",
    "leaf_network": "",
    "cut_failure": "base hb orders ho",
    "counterexample": "",
    "arbitrary_labels": "H h v hv i",
    "metric_defect": "w hw",
    "witness_partition": "",
    "witness_call": "",
    "witness_distances": "w hw",
    "witness_no_geodesic_subdivision": "w hw orders ho",
    "witness_repetition": "orders ho",
    "witness_cut": "orders ho",
    "witness_cut_and_drawing": "",
    "boolean_drawing": "F P u h p"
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
    header = definitions if challenge else f"""module

public import {library}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open Finset A2 Choices
open scoped BigOperators NNReal
variable {{m : ℕ}}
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
