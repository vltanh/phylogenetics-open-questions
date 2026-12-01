#!/usr/bin/env python3
"""Generate or check the independent Palomar interfaces. Does not run Lean."""
from pathlib import Path
import argparse
import json
import re

LEAN = Path(__file__).resolve().parents[1]
NAMESPACE = "LogDetAnomalies"
TARGET = LEAN / "palomar" / NAMESPACE
ARGUMENTS = {
    "survival_bounds": "hk hab",
    "hazard_mass": "k a b",
    "early_closed": "hks",
    "early_bounds": "hs hk hab",
    "stage_bounds": "hs hk ha hab ht0 ht",
    "root_bounds": "hs hk",
    "physical_coefficients": "c r hs",
    "physical_gain_bounds": "c r hs",
    "routing_identity": "p q alpha",
    "square_decomposition": "he0 he1 h q",
    "no_zone_below_threshold": "he0 he1 hq0 hq1 hh",
    "zone_exists_iff": "he0 he1",
    "common_inheritance_positive": "he0 he1 hq0 hq1",
    "correlation_threshold_iff": "hk",
    "discriminant_positive": "he0 he1 hh",
    "root_factorization": "hh hd",
    "roots_inside": "he0 he1 hh",
    "full_interval": "he0 he1 hh q",
    "interval_width": "hh",
    "correlation_monotone": "hk hq0 hq1 hab",
    "literal_network_display": "",
    "literal_network_edges": "",
    "routing_weights": "hq0 hq1 ha0 ha1",
    "physical_transforms_positive": "c r hs hq0 hq1 ha0 ha1",
    "jc_determinant": "x",
    "jc_logdet": "x hx",
    "jc_order_iff": "hx hy",
    "network_anomaly_iff": "c r hs hq0 hq1 ha0 ha1",
    "uniform_contrast_bound": "hg heps0 heps1 ha0 ha1 hq0 hq1 he0 he1 hk hhalf hbudget",
    "network_uniform_interval": "c r hs heps0 heps1 ha0 ha1 hhalf hbudget",
    "arbitrary_conditional_coverage": "c hs hshared hancestral heps0 heps1 ha0 ha1",
    "network_zone_exists_iff": "c r hs ha0 ha1",
    "network_interval": "c r hs ha0 ha1 hq0 hq1 hzone",
    "network_common_inheritance": "c r hs hq0 hq1",
}


def rendered():
    definitions = (LEAN / NAMESPACE / "Defs.lean").read_text()
    assert not re.search(r"\b(theorem|lemma|axiom|sorry|admit|native_decide)\b", definitions)
    declarations = {}
    for path in sorted((LEAN / NAMESPACE).glob("*.lean")):
        source = path.read_text()
        # No proof placeholders or evaluator shortcuts in proved source.
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source), path
        for match in re.finditer(r"^theorem\s+(\w+)\b([\s\S]*?) := by\n", source, re.M):
            name = match.group(1)
            assert name not in declarations
            declarations[name] = match.group(0)[:-len(" := by\n")]
    assert set(declarations) == set(ARGUMENTS), sorted(set(declarations)^set(ARGUMENTS))
    head = "namespace LogDetAnomaliesChallenge\n\nopen LogDetAnomalies\n\n"
    challenge = definitions + "\n" + head
    solution = "import LogDetAnomalies.Main\n\nnoncomputable section\n\n" + head
    for name, args in ARGUMENTS.items():
        header = declarations[name]
        challenge += header + " := by\n  sorry\n\n"
        solution += header + " := by\n  exact " + NAMESPACE + "." + name
        solution += (" " + args if args else "") + "\n\n"
    challenge += "end LogDetAnomaliesChallenge\n"
    solution += "end LogDetAnomaliesChallenge\n"
    comparator = {
        "challenge_module": NAMESPACE + ".Challenge",
        "solution_module": NAMESPACE + ".Solution",
        "theorem_names": ["LogDetAnomaliesChallenge."+x for x in ARGUMENTS],
        "definition_names": [],
        "permitted_axioms": ["propext","Quot.sound","Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import LogDetAnomalies.Main\n\n"
    audit += "\n".join("#print axioms LogDetAnomalies."+x for x in ARGUMENTS)+"\n"
    return {
        TARGET / "Challenge.lean": challenge,
        TARGET / "Solution.lean": solution,
        TARGET / "comparator.json": json.dumps(comparator,indent=2)+"\n",
        LEAN / "scripts" / "Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    for path, content in rendered().items():
        if args.check:
            assert path.read_text() == content, f"stale generated file: {path}"
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(content)
    print(json.dumps({"targets":len(ARGUMENTS),"definitions":"byte-for-byte copied",
                      "interfaces":"exact headers copied","source_admissions":0,
                      "lean_compilation":"not run"},indent=2))


if __name__ == "__main__":
    main()
