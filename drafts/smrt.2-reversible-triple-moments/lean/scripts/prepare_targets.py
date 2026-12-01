#!/usr/bin/env python3
"""Maintain independent Palomar theorem statements from the declared source map.

This writes source files only. It does not compile or validate Lean terms.
Run audit_source.py afterwards; use Comparator for independent kernel replay.
"""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
TARGETS = [
    ("Lemma 2.1(a)", "integral_laplaceWindow", "z h"),
    ("Lemma 2.1(b)", "continuous_laplaceWindow", ""),
    ("Lemma 2.1(c)", "laplaceWindow_nonneg", "hh"),
    ("Lemma 2.1(d)", "decayBridge_eq", "u v h"),
    ("Lemma 2.1(e)", "decayBridge_symm", "u v h"),
    ("Lemma 2.1(f)", "decayBridge_nonneg", "u v hh"),
    ("Lemma 2.2 (finite-kernel identity)", "geneMoment_factor",
     "π f g k K A B C ea eb ec ee balance hA hB hC hK"),
    ("Lemma 2.2 (spectral specialization)", "geneMoment_spectral",
     "π f g k K A B C α β γ ε x y z balance hA hB hC hK"),
    ("Theorem 3.1", "historyMoment_closed", "c a b h r t A B C x y z hx hy hz hL"),
    ("Theorem 3.1 (physical-domain corollary)", "historyMoment_closed_nonneg",
     "c a h r A B C hb ht hx hy hz"),
    ("Theorem 3.2", "triple_inversion", "φ ψ complete p a b c"),
    ("Corollary 3.3", "clock_formula", "c a b s h x y z"),
    ("Corollary 3.4", "zero_mode", "a b h r t A B C ha hb"),
    ("Corollary 3.5", "cherry_symmetry", "c a b h r t A B C x y z"),
    ("Corollary 3.6", "finite_mixture_closed", "w c a b h r t A B C x y z hx hy hz hL"),
]


def main():
    declarations = {}
    origins = {}
    for p in (ROOT/"ReversibleTriples").glob("*.lean"):
        for m in re.finditer(r"(?m)^theorem (\w+)([\s\S]*?) := by", p.read_text()):
            declarations[m.group(1)] = "theorem "+m.group(1)+m.group(2)
            origins[m.group(1)] = str(p.relative_to(ROOT))
    defs = (ROOT/"ReversibleTriples/Defs.lean").read_text()
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
    shared = defs[defs.index(begin):defs.index(end)+len(end)]
    dest = ROOT/"palomar/ReversibleTriples"
    dest.mkdir(parents=True, exist_ok=True)
    imports = "".join(line + "\n" for line in defs.splitlines() if line.startswith("public import Mathlib."))
    head = "module\n\n" + imports + "\n@[expose] public section\n\n"
    sharedhead = ("\nnoncomputable section\nnamespace ReversibleTriplesChallenge\n"
                  "open ReversibleTriples MeasureTheory\nopen scoped BigOperators\n\n")
    challenge = head+shared+sharedhead
    solution = ("module\n\npublic import ReversibleTriples.Main\n\n"
                "@[expose] public section\n"+sharedhead)
    mapping = []
    for source, name, args in TARGETS:
        signature = declarations[name]
        challenge += f"/-- {source}. Independent statement; intentional proof hole. -/\n{signature} := by\n  sorry\n\n"
        solution += f"/-- {source}. Same statement as the independent Challenge. -/\n{signature} := by\n  exact ReversibleTriples.{name}{(' '+args) if args else ''}\n\n"
        mapping.append(dict(source=source, declaration="ReversibleTriples."+name,
                            module=origins[name], target="ReversibleTriplesChallenge."+name))
    tail = "end ReversibleTriplesChallenge\nend\n"
    (dest/"Challenge.lean").write_text(challenge+tail)
    (dest/"Solution.lean").write_text(solution+tail)
    (dest/"comparator.json").write_text(json.dumps({
        "challenge_module": "ReversibleTriples.Challenge",
        "solution_module": "ReversibleTriples.Solution",
        "theorem_names": [m["target"] for m in mapping],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }, indent=2)+"\n")
    (ROOT.parent/"theorem-map.json").write_text(json.dumps(mapping, indent=2)+"\n")
    print(f"Prepared {len(mapping)} independent statement pairs (no compilation)")


if __name__ == "__main__":
    main()
