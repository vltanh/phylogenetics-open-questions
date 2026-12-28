"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "LinkedNetwork"
directory = root / "palomar" / library
namespace = library
targets = {
    "representatives": "D S i",
    "cut_partition": "D S g i j k hj hk",
    "fusion": "f S i j h k",
    "separation": "N D S hs",
    "dispatch_all": "S i σ hσ hs j x hj hx",
    "reaches_root": "N D W",
    "final_base": "D S f e i hi",
    "survival": "D i S",
    "first_mark": "D f i A S hi",
    "jukes_cantor": "x h a c",
    "clock_rate": "D",
    "generator_identity": "D f F S",
    "contract": "hK hF h",
    "poisson_tail": "hx k",
    "edge": "hx hK hF n",
    "compose": "hp hF hg n",
    "budget_limit": "p",
    "absorption": "D k S",
    "ancestral": "D Y k",
    "harmonic": "D Y F",
    "certificate": "N w Y m k",
    "mass": "N w m k",
    "records": "D p Y",
    "elimination": "N w Y m",
    "average": "T a c f ha h hp hf",
    "mean_cost": "ha h m",
    "phase_bound": "e m a F hF s",
    "enclosure": "N e Y m k",
    "grid_cover": "R z r",
    "mesh_bound": "N R j m k",
    "prune": "B Y m k w h c hc",
    "precision": "S hε",
    "fit": "S Y m k r ε h c hc best",
    "global_search": "S hS Y hδ",
    "balance": "hβ hr h",
    "linkage": "hβ hr e",
    "pair_values": ""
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
definitions = {"Common", "Core", "Genome", "Network", "Boxes", "Grid", "Trace", "Records", "Pair"}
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
