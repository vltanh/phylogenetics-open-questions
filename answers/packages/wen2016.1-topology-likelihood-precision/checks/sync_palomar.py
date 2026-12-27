"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "NetworkPrecision"
directory = root / "palomar" / library
namespace = library
targets = {
    "switching_display": "N b",
    "weighted_minorization": "N t ht γ hg g",
    "weighted_law": "N t ht γ hg",
    "finite_length_coupling": "N length hpos",
    "marginal_switch_bound": "N length hpos g",
    "integer_gap_lengths": "N",
    "scaled_likelihood_gap": "N g",
    "relative_evaluation_decides_containment": "N g estimate accuracy",
    "absolute_evaluation_decides_containment": "N g estimate accuracy",
    "recover_count": "N g estimate accuracy",
    "display_count": "N g estimate accuracy",
    "weighted_sampling": "N t γ f hf s hs z hz",
    "additive_sampling_bound": "N length hpos f hf s eps delta heps hdelta hs",
    "indicator_relative_sampling_bound": "N length hpos g pStar hp s zeta delta hzeta hdelta hs",
    "joint_sampling": "N t l Γ f hf s z hz hs",
    "factor_sampling": "N t l Γ f hf s hs z a hz ha h pStar hp",
    "poisson_rejection": "a ha",
    "poisson_survival": "a b",
    "poisson_split": "a b i j",
    "timeout_bound": "μ f g cost hf hg bf bg mc bc B hB agrees s hs d hd"
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
heads = {}
for n, body in re.findall(r"^theorem Proof\.(\w+)([\s\S]*?) := by\n", source, re.M):
    assert n not in heads and "theorem " not in body
    heads[n] = "theorem " + n + body.replace('(_hpos :', '(hpos :') + " := by\n  "
assert set(heads) == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", p.read_text()), p
definitions = {"Core", "Common"}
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
open Finset MeasureTheory Real
open scoped Classical

variable {{n : ℕ}} {{X : Type}} [fx : Fintype X] [dx : DecidableEq X]
"""
    body = []
    for n, args in targets.items():
        proof = "sorry" if challenge else f"exact Proof.{n} {args}".rstrip()
        if n == "integer_gap_lengths" and not challenge:
            proof = ("exact (fun (_ : Fintype X) (_ : DecidableEq X) =>\n"
                     "    Proof.integer_gap_lengths N) fx dx")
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
