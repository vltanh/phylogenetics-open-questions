"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "SampledNetwork"
directory = root / "palomar" / library
namespace = "SampledNetworkChallenge"
targets = {
    "decode_pairs": "N hN τ ht Q lo up",
    "compressed_identification": "N M hn hm τ σ tn tm eq",
    "displays_iff": "N M hn hm τ σ tn tm",
    "stack_ambiguity": "",
    "pooled_ambiguity": "",
    "temporal_reconstruction": "N M hN hM τ σ tN tM e",
    "compatible_models": "N M hn hm τ σ tn tm Q a b c d",
    "local_switching": "N hN S hS s t hs ht same",
    "count_local_restrictions": "N hN S hS k hk",
    "local_cluster": "N hN C hC",
    "triple_projection": "N hN a b c hab hac hbc",
    "witness_union_bound": "w β hβ nonneg total target witnesses event record no_false minmass covered",
    "witness_replacement_bound": "w β hβ nonneg total target witnesses event record no_false minmass covered changed b at_most margin",
    "sampled_pairs": "N hN τ ht k level w sw nonneg total legal α β hα hβ law R showing",
    "pair_tail": "N hN τ ht k level w sw nonneg total legal α β hα hβ law R hα1 showing b D change",
    "sampled_trees": "N hN k level w sw nonneg total legal β hβ law",
    "sampled_clusters": "N hN k level w sw nonneg total legal α β hα hβ law R showing",
    "unrevealed_bits_lower": "m g η hη estimate",
    "pendant_networks": "g hg",
    "sample_necessity": "g m hg η δ hη hδ high",
    "corrupted_networks": "g hg",
    "tail_scale": "m g b η hη"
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
open SampledNetwork Finset Relation
open scoped BigOperators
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
