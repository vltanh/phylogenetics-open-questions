#!/usr/bin/env python3
"""Generate/check independent statements, source-aligned Solutions and audits.

The Challenge imports only Mathlib and repeats the definitions verbatim. It
never imports the proof library. Comparator is the later kernel-level gate;
this script only checks source-level synchronization.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
 ("gene_contrasts", "u v w d"),
 ("jc_channel_pair", "a b i j"),
 ("jc_channel_third", "a b c i j k"),
 ("waitMoment_eq", "hc hk z"),
 ("truncatedWait_eq", "hc hk z d"),
 ("coalescent_pair_formula", "hc t"),
 ("coalescent_triple_formula", "hc s t"),
 ("coalescent_algebraic_bridge", "hc s t"),
 ("pattern_law_moments", "p₀ p₁ p₂ p₄"),
 ("pattern_law_reconstruction", "p₀ p₁ p₂ p₄ x z y hn hx hz hy"),
 ("feasible_iff_realizable", "x z y"),
 ("parameters_unique", "hp hq hx hz hy"),
 ("inverse_recovers", "hp"),
 ("explicit_rate_inverse", "ha ha1"),
 ("parameters_time_coordinates", "hp"),
 ("pair_fibre", "hx hxa ha1"),
 ("independent_leaf_invariance", "x₁₂ x₁₃ x₂₃ y r₁ r₂ r₃ h₁ h₂ h₃ hx₁₂ hx₁₃ hx₂₃"),
 ("all_pairs_recovery", "ha τ"),
 ("ratio_enclosure", "hxL hzL hyL hx hz hy"),
]


def expected_files():
    defs=(ROOT/"TripleCalibration/Defs.lean").read_text()
    start=defs.index("-- BEGIN SHARED DEFINITIONS")
    end=defs.index("-- END SHARED DEFINITIONS")+len("-- END SHARED DEFINITIONS")
    shared=defs[start:end]
    source="\n".join((ROOT/f"TripleCalibration/{p}.lean").read_text() for p in ["Coalescent","Inverse"])
    signatures=[]
    for name,args in TARGETS:
        m=re.search(r"(?m)^theorem "+re.escape(name)+r"\b",source)
        if not m:
            raise ValueError(f"missing theorem {name}")
        stop=source.index(":= by",m.start())
        signatures.append((name,args,source[m.start():stop].rstrip()))
    header="namespace TripleCalibrationChallenge\nopen TripleCalibration\nopen scoped BigOperators\nnoncomputable section\n\n"
    footer="end\nend TripleCalibrationChallenge\n"
    challenge="import Mathlib\n\n"+shared+"\n\n"+header
    solution="import TripleCalibration.Inverse\n\n"+header
    for name,args,sig in signatures:
        challenge+=sig+" := by\n  sorry\n\n"
        solution+=sig+f" := by\n  exact TripleCalibration.{name} {args}\n\n"
    challenge+=footer
    solution+=footer
    config={"challenge_module":"TripleCalibration.Challenge",
            "solution_module":"TripleCalibration.Solution",
            "theorem_names":["TripleCalibrationChallenge."+n for n,_ in TARGETS],
            "definition_names":[],"permitted_axioms":["propext","Quot.sound","Classical.choice"],
            "enable_nanoda":True}
    audit="import Lean.Elab.Command\nimport TripleCalibration.Solution\nimport TripleCalibration.Inverse\n\n"+"\n".join(
        "#print axioms TripleCalibration."+n for n,_ in TARGETS)+"\n"
    audit += '\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n  let modules : List Name := [`TripleCalibration.Coalescent, `TripleCalibration.Defs, `TripleCalibration.Inverse, `TripleCalibration.Solution]\n  let mut checked : Nat := 0\n  for (m, d) in env.header.moduleNames.zip env.header.moduleData do\n    if modules.contains m then\n      for c in d.constNames do\n        let axioms ← Lean.collectAxioms c\n        unless axioms.all allowed.contains do\n          throwError "{c} depends on {axioms}"\n        checked := checked + 1\n  unless checked > 0 do\n    throwError "No declarations audited"\n  logInfo m!"Audited {checked} public/private declarations."\n'
    return {"palomar/TripleCalibration/Challenge.lean":challenge,
            "palomar/TripleCalibration/Solution.lean":solution,
            "palomar/TripleCalibration/comparator.json":json.dumps(config,indent=2)+"\n",
            "scripts/Audit.lean":audit}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    for rel,content in expected_files().items():
        path=ROOT/rel
        if args.check:
            assert path.read_text()==content, f"out of sync: {rel}"
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(content)
    for path in (ROOT/"TripleCalibration").glob("*.lean"):
        code=re.sub(r"/\-.*?\-/","",path.read_text(),flags=re.S)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",code),path
    assert "sorry" not in (ROOT/"palomar/TripleCalibration/Solution.lean").read_text()
    print(f"{len(TARGETS)} statements and shared definitions synchronized; no proof holes in library/Solution")
    print("This synchronization script checks sources only; executed build and kernel evidence is recorded separately.")


if __name__=="__main__":
    main()
