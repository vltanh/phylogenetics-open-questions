"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "TemporalTraversal"
directory = root / "palomar" / library
namespace = "TemporalTraversalChallenge"
targets = {
    "step_private": "A B e hA h",
    "quadratic_route": "A k c d hA hc hd",
    "fixed_tier_connected": "A k c d hA hc hd",
    "first_step_connected": "A B C k hA hB hC",
    "monotone_route": "A k j c d hA hc hd le",
    "block_lower": "a b w z k p d ok",
    "bounded_parent": "A k target hA ht",
    "convergent_route": "A k target hA ht",
    "tree_reticulation_boundary": "A B B' C hA h₁ h₂ h₁' h₂'",
    "profile_components": "A c d p hc hd",
    "four_label_indexed": "c d hc hd",
    "four_label_profile_components": "c d hc hd",
    "block_progress": "A S d p tr g r",
    "unique_schedule": "allow key A T B U V ds es h g eq",
    "schedule_extension": "allow key limit rich lim A T B ds k p a h"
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
for module in ("RouteDefs", "BlockDefs"):
    assert not re.search(r"^(?:lemma|theorem)\s", (root / library / (module + ".lean")).read_text(), re.M)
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
    module = library + ".BlockDefs" if challenge else library
    header = f"""module

public import {module}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open TemporalTraversal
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
