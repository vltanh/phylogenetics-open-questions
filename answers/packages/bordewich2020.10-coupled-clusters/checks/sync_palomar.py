"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "CoupledClusters"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "domination": "hp",
    "cluster_relaxation": "hp h",
    "rank_eq_indegree_two": "h",
    "switching_count": "h",
    "normal_switching": "n s hx",
    "clade_card": "n s",
    "width_add_requirements": "decomp ends",
    "network_width": "n",
    "width_copied": "positive decomp",
    "host_bound": "hp h",
    "read_host": "hp ok",
    "index_exists": "",
    "build_iff": "ne",
    "template_iff": "hp",
    "extract": "n h",
    "cleanup": "h big",
    "assemble": "hp ok",
    "assembly_iff": "hp",
    "anchor_cap_of": "h cap",
    "residual_common_switching_of": "h near cap",
    "anchor_cap": "hp h",
    "residual_common_switching": "h near",
    "packing": "hp near le",
    "complete_row": "hp m",
    "options_bound": "hp m",
    "advance_iff": "hp sub h le fuel",
    "search": "hp ok",
    "fpt_couplings_of_run": "run",
    "fpt_selected_width_of_run": "run",
    "fpt_anchors_of_run": "run"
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
definitions = {"Common"}
seen = set()
while definitions - seen:
    stem = next(iter(definitions - seen))
    seen.add(stem)
    text = (root / library / (stem + ".lean")).read_text()
    assert "theorem Proof." not in text
    for n in re.findall(r"^(?:public )?import (\S+)", text, re.M):
        if n.startswith(library + "."):
            definitions.add(n.split(".")[-1])
        else:
            assert n.startswith("Mathlib."), n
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
open CoupledClusters Finset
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
