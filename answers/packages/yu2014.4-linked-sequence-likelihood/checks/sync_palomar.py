"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "SequenceML"
directory = root / "palomar" / library
namespace = library
targets = {
    "shared_trace": "x tr",
    "strand_transfer": "r t",
    "trace_likelihood": "x tr",
    "merger_bound": "r F",
    "full_integrals": "c x V k d F h t tr",
    "hazard_drop": "c r F G h",
    "segment_weight": "c r F t tr",
    "integrate_power": "D A b t d l",
    "integrate_spectrum": "x m D A b t d l h",
    "spectrum_bound": "c r B k F",
    "edge_transfer": "c x V B h k F t tr",
    "root_transfer": "c o k F tr",
    "linkage": "",
    "settings": "d x a",
    "route_transfer": "x g V B h F L M",
    "send_transfer": "d w x e i p V B h F H",
    "vertex_transfer": "N d w x e i V B h H",
    "alignment_polynomial": "N d w x e atNode o",
    "sequence_ml": "N x ls h",
    "normalization": "N d w x e atNode",
    "network_law": "N d x h atNode",
    "column_product": "x m",
    "profile_bound": "x",
    "mode_response": "N d atNode r q e",
    "compress": "N d atNode x",
    "ranked_clock": "D C hd hc divides δ h l",
    "substitution": "c x",
    "program_score": "c x h",
    "box_bound": "p l x u δ h g a b e",
    "upper_certificate": "p b a m k r h x c",
    "closed_maximum": "p",
    "global_fit": "C m",
    "fit_to_tolerance": "C ε h",
    "trio_mixture": "d w o g",
    "paired_fit": "d w o u h k e g"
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
definitions = {"Common", "Core", "Fixture", "Profile", "Network", "Search", "Process", "Spectrum"}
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
