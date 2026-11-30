#!/usr/bin/env python3
"""Generate/check independent Challenge definitions and identical target headers."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Main", "histories_permutation", "hp h"),
    ("Bridge", "terminal_product", "bs f c"),
    ("Bridge", "grouped_histories_bridge", "bs f"),
    ("Bridge", "chronological_compression", "fs bs hgroup A"),
    ("Main", "choices_compression", "fs f"),
    ("Main", "block_histories_compression", "bs f"),
    ("Main", "evidence_compression", "bs A"),
    ("Main", "joint_compression", "cs ds h"),
    ("Main", "clade_moment_compression", "cs ds ac ad p q"),
    ("Main", "rising_add", "a n m"),
    ("Main", "clade_zero_moment", "cs ds ac ad"),
    ("Positive", "compiled_nonnegative", "bs h"),
    ("Positive", "clade_weight_nonnegative", "cs ds hc hd A Z hA hZ a b"),
    ("Positive", "clade_weights_sum", "cs ds A hZ"),
    ("Main", "independent_evidence", "ns A"),
    ("Main", "refresh_semigroup", "π hπ r s f"),
    ("Main", "average_refresh", "π hπ r f"),
    ("Main", "refresh_clade_covariance", "q r"),
    ("Main", "integrated_clade_covariance", "q A r hA"),
    ("Cost", "choicePoly_length", "fs"),
    ("Cost", "compiled_length", "bs"),
    ("Cost", "pmul_ops_bound", "p q"),
    ("Cost", "compiled_ops_bound", "bs"),
    ("Cost", "compiled_ops_quadratic", "bs h"),
]


def generated():
    defs=(ROOT/"CorrelatedConcordance/Defs.lean").read_text()
    challenge=defs+"\nnamespace CorrelatedConcordanceChallenge\n\nopen CorrelatedConcordance\n\n"
    solution="import CorrelatedConcordance.Cost\n\nset_option autoImplicit false\n\nnamespace CorrelatedConcordanceChallenge\n\nopen CorrelatedConcordance\n\n"
    for module,name,args in TARGETS:
        src=(ROOT/f"CorrelatedConcordance/{module}.lean").read_text()
        match=re.search(r"^theorem "+re.escape(name)+r"\b[\s\S]*? := by",src,re.M)
        if match is None: raise ValueError(f"missing declaration {module}.{name}")
        header=match.group(0).removesuffix(" := by")
        challenge+=header+" := by\n  sorry\n\n"
        solution+=header+f" := by\n  exact CorrelatedConcordance.{name} {args}\n\n"
    challenge+="end CorrelatedConcordanceChallenge\n"
    solution+="end CorrelatedConcordanceChallenge\n"
    config={"challenge_module":"CorrelatedConcordance.Challenge",
            "solution_module":"CorrelatedConcordance.Solution",
            "theorem_names":["CorrelatedConcordanceChallenge."+n for _,n,_ in TARGETS],
            "definition_names":[],
            "permitted_axioms":["propext","Quot.sound","Classical.choice"],
            "enable_nanoda":True}
    audit="import CorrelatedConcordance.Cost\n\n"+"\n".join(
        "#print axioms CorrelatedConcordance."+n for _,n,_ in TARGETS)+"\n"
    return {ROOT/"palomar/CorrelatedConcordance/Challenge.lean":challenge,
            ROOT/"palomar/CorrelatedConcordance/Solution.lean":solution,
            ROOT/"palomar/CorrelatedConcordance/comparator.json":json.dumps(config,indent=2)+"\n",
            ROOT/"scripts/Audit.lean":audit}


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    for path,content in generated().items():
        if args.check:
            assert path.read_text()==content, f"out of sync: {path}"
        else: path.write_text(content)
    for path in (ROOT/"CorrelatedConcordance").glob("*.lean"):
        # Remove comments before searching for admissions.
        source=re.sub(r"/\-[\s\S]*?\-/|--[^\n]*", "", path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b",source),path
    print(f"PASS: {len(TARGETS)} matching targets, exact shared definitions, no library admissions")


if __name__=="__main__": main()
