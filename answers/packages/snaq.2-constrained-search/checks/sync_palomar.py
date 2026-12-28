"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "ConstrainedSearch"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "arc_rank": "N x e",
    "path_change": "N x y h a p q",
    "lost_side": "N x y h a p q",
    "cycle_support": "N one root v h s",
    "cycle_local": "N one root sep",
    "key_exact": "N v i cover z",
    "sampled": "N v i cover x z",
    "local_step": "N T ok x v z",
    "sound": "N T ok x v z",
    "complete": "N locality",
    "laminar": "N one T ok x u v",
    "crossing_witness": "N T ok bin root p tax a b",
    "incompatible": "N one T ok x p q conflict",
    "one_switch": "N one T ok bin root p tax a b",
    "complemented": "f u",
    "displayed_literal": "N one T ok bin root p tax a b want",
    "actual_literal": "N one root bin sep p tax a b want",
    "sample_rule": "f u x",
    "joint_sample": "F u x",
    "feasible": "F u",
    "pairwise_test": "F u",
    "constrained": "N one root bin sep P tax a b want",
    "product": "F u p",
    "search": "F u cost w"
}
labels = {
    "arc_rank": "lem:cycle",
    "path_change": "lem:cycle",
    "lost_side": "lem:cycle",
    "cycle_support": "lem:cycle",
    "cycle_local": "lem:cycle",
    "key_exact": "lem:rows",
    "sampled": "lem:rows",
    "local_step": "lem:rows",
    "sound": "lem:rows",
    "complete": "lem:rows",
    "laminar": "lem:rows",
    "crossing_witness": "lem:cross",
    "incompatible": "lem:cross",
    "one_switch": "thm:literal",
    "complemented": "thm:literal",
    "displayed_literal": "thm:literal",
    "actual_literal": "thm:literal",
    "sample_rule": "thm:filter",
    "joint_sample": "thm:filter",
    "feasible": "thm:filter",
    "pairwise_test": "thm:filter",
    "constrained": "thm:filter",
    "product": "prop:weights",
    "search": "prop:search"
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
heads = {}
for n, body in re.findall(r"^theorem (\w+)([\s\S]*?) := by\n", source, re.M):
    assert n not in heads and "theorem " not in body
    heads[n] = "theorem " + n + body.replace('(_ha :', '(ha :') + " := by\n  "
assert set(heads) == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", p.read_text()), p
definitions = {"Defs"}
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
    '("' + labels[n] + '", ``' + library + "." + n + ")" for n in targets) + "]")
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
open ConstrainedSearch
variable {{V H I : Type}}
"""
    body = []
    for n, args in targets.items():
        proof = "sorry" if challenge else f"exact ConstrainedSearch.{n} {args}".rstrip()
        statement = heads[n]
        if n in {"sample_rule", "joint_sample", "feasible", "pairwise_test", "product", "search"}:
            statement = statement.replace("theorem " + n, "theorem " + n + " [DecidableEq H]")
        body.append(statement + proof)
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
