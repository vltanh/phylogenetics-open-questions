"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "CircularValidation"
directory = root / "palomar" / library
namespace = library
targets = {
    "circular_coordinates": "d hd",
    "coordinate_error": "d observed ε h σ p",
    "quartet_gap_error": "d observed ε h q",
    "intrinsic_weight": "d h B b",
    "isolation_error": "d observed ε h B b σ",
    "canonical_split": "d B b σ h",
    "isolation_conflict": "d o B C t b c",
    "mixture": "w h D σ b",
    "star_alias": "",
    "crossing_quartet_lower_bound": "d hc p q hp hq hx",
    "strongest_pair_exists": "hn w",
    "selected_order_joint_soundness": "d observed ε h σ q",
    "selected_order_level": "μ d observed σ picked ε α hconf",
    "selected_order_power": "d observed ε h hc p q u v hbest hu hv hx hmargin",
    "wrong_order_example": "",
    "fit_exists": "d h",
    "fit_stability": "d o f g hd ho",
    "coefficient_norm": "d o a b p m",
    "dual_certificate": "o f a",
    "trial_interval": "d o f g z ε e y b a k h p u",
    "residual_test": "d o g z ε h a b",
    "projected_crossing": "",
    "joint_coverage": "d o ε y b h",
    "joint_level": "μ d o y e ε α h",
    "iid_bound": "μ D b m L ε r t u h",
    "hoeffding_level": "μ D b m L α r a u hn hs h",
    "stable_circular_order": "d decisionRegion order hclosed hcorrect",
    "circular_consistency_radius": "hn d hnotTree hc",
    "fast_consistency": "hn d y a region order hc k μ o path f p q best ε s t",
    "support_recovery": "hn d b",
    "consistent": "hn d b μ o c ε e s t"
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
heads = {}
for n, body in re.findall(r"^theorem Proof\.(\w+)([\s\S]*?) := by\n", source, re.M):
    assert n not in heads and "theorem " not in body
    heads[n] = "theorem " + n + body.replace('(_hn :', '(hn :').replace('(_hc :', '(hc :') + " := by\n  "
assert set(heads) == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", p.read_text()), p
definitions = {"Common", "Six", "Core", "Contrast", "Mixture", "Fit", "Framework", "Sampling"}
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
open Finset Filter Topology MeasureTheory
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
