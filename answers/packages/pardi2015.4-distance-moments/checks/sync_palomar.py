"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "DistanceMoments"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "paths": "N n",
    "cactus_responses": "N hN len hpos path hpath",
    "distinguish": "Z u a q",
    "moment_scan": "Z u p hp ha hq",
    "display_law": "Z W u v p q hp hq a b hu hv",
    "same_skeleton_length_fiber": "N M hN hM hs lenN lenM hposN hposM pathN pathM hn hm p q hp hq",
    "network": "N M n m L R l r F G u v p q hp hq",
    "deconvolve": "μ ε p Z Q b",
    "threshold": "m r τ a b u v",
    "grouping": "Z u p hp a Q T i j s t r τ b v",
    "stability": "l τ m r h a b v t g",
    "stable_group": "Z u p hp a Q T i j s t l τ r h b",
    "coding": "Z",
    "positive_reports": "record p hp Z η hη u base hb",
    "report_fiber": "N M n m L R l r F G u v p q hp hq record decode i j η hη base",
    "brier": "P Q h",
    "sample_bound": "P Q h d n a",
    "bayes": "R p π u i j n",
    "selection": "F L p hp record decode d η hη u base hb π t i j n"
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
heads = {}
for n, body in re.findall(r"^theorem Proof\.(\w+)([\s\S]*?) := by\n", source, re.M):
    assert n not in heads and "theorem " not in body
    heads[n] = "theorem " + n + body.replace('(_hn :', '(hn :') + " := by\n  "
assert set(heads) == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", p.read_text()), p
definitions = {"Defs", "Inference", "Sensor", "Decision", "Common"}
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
    '("' + n + '", ``' + library + ".Proof." + n + ")" for n in targets) + "]")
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
open DistanceMoments Finset Filter Topology MeasureTheory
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
