"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "ReticulateTargets"
directory = root / "palomar" / library
namespace = "ReticulateTargetsChallenge"
targets = {
    "target_form": "N M b",
    "row_bound": "N S m",
    "exact_search": "N h q surv tc k",
    "pivot_rule": "N surv tc k T M hm",
    "unrestricted_finite": "N h q surv tc",
    "exact_minimum": "N h surv tc k",
    "decision_spec": "N h q s tc k",
    "search_limit": "N h q s tc",
    "isolate": "B H x b k l S m",
    "combine": "B H x b k l I O i o",
    "level_one_targets_tree_child": "N M hN hM",
    "level_one_families": "N h q F s tc",
    "nonterminal_obstruction": "N hN hwide",
    "short_arm_common_survivor": "N M hN hshort hM",
    "finite_orchard_subnetwork_cover": "N hN",
    "finite_tcs_subnetwork_cover": "N hN",
    "tcs_subnetwork_obstruction": "N hN hretic hbad",
    "equal_finite_subnetwork_optima": "N hN hgood",
    "tcs_survival_obstruction": "N b t",
    "tcs_survival": "N b q",
    "tcs_survival_value": "N b k",
    "short_shape_values": "P hids hP",
    "survival_fork_triangle": "P hids hP",
    "exact_subnetwork_cover_value": "P hids hP",
    "level_one_values": "N h s",
    "stuck_display": "N h hi",
    "hereditary_iff": "N h",
    "full_classification": "N h"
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
open ReticulateTargets ReticulateTargets.Network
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
