"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "WangNetworkSpine"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "zero_profile_member": "M C",
    "longest_chain_attained": "profiles",
    "single_path_lower": "R path hpath exceptions hcover",
    "one_spine_realizes": "M",
    "schedule_exists": "S e",
    "schedule_lower": "M r k t N h",
    "schedule_upper": "M r k t",
    "general_ratio": "M r k t",
    "recoding_transfer": "M R f e k h",
    "compress": "M",
    "partition_exists": "M",
    "off_component_support": "M C hC hconn d hcomp",
    "attachment_family_laminar": "M hnorm parts hp",
    "fibre_children_exact": "M hnorm parts hp C hc",
    "decomposed_spines_realize": "M hnorm parts hp",
    "projected_haplotype_lower": "M C N h",
    "separated_lower": "M T hsep hv N h",
    "published_conflict_component_lower": "M hnorm parts hp N h",
    "certified_approximation": "M hnorm parts hp",
    "exact_saturated_chain": "M h",
    "exact_one_per_component": "M hnorm parts hp hone",
    "aggregate_lower": "M hnorm parts hp N h",
    "span_bound": "M hnorm parts hp",
    "combined_ratio": "M hnorm parts hp T hs hw r k t"
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
heads = {}
for n, body in re.findall(r"^theorem Proof\.(\w+)([\s\S]*?) := by\n", source, re.M):
    assert n not in heads and "theorem " not in body
    heads[n] = "theorem " + n + body.replace('(_hC :', '(hC :').replace('(_hnorm :', '(hnorm :') + " := by\n  "
assert set(heads) == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", p.read_text()), p
definitions = {"Common", "Defs", "Scores", "Plans"}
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

public import {library}{'.Scores' if challenge else ''}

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
