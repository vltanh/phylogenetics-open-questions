#!/usr/bin/env python3
"""Regenerate isolated Challenge and exact-signature Solution. No Lean invocation."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
FILES = ["Defs", "Spectral", "Dominance", "Bellman", "Witness", "Main"]
DECL = re.compile(r"^(?:@\[[^\n]*\]\s*)? ?(abbrev|def|structure|inductive|theorem) ([A-Za-z_][A-Za-z_0-9]*)\b", re.M)
STOP = re.compile(r"^(?:end(?:\s|$)|namespace\s|variable\s|open\s|noncomputable\s)", re.M)
DEFINITIONS, THEOREMS = [], {}
for stem in FILES:
    source = (ROOT/"IntegerPAM"/(stem+".lean")).read_text()
    starts = list(DECL.finditer(source))
    for i, match in enumerate(starts):
        end = starts[i+1].start() if i+1 < len(starts) else len(source)
        stop = STOP.search(source, match.end(), end)
        if stop:
            end = stop.start()
        text = source[match.start():end].rstrip()
        # Strip comments attached to the following declaration.
        at = text.find("\n/--")
        if at >= 0:
            text = text[:at].rstrip()
        kind, name = match.groups()
        if kind == "theorem":
            THEOREMS[name] = text.split(":=", 1)[0].strip()
        else:
            DEFINITIONS.append((kind, name, text))

SELECTED = {
    "eval_subsequence": "step offset n f",
    "eval_product": "gap factors table n",
    "spectral_power": "c n",
    "table_eval": "c i j n",
    "likelihood_positive": "c gap hgap factors n",
    "likelihood_nonnegative": "c he gap factors",
    "tail_error": "f c n",
    "tail_exists": "f hpositive hf",
    "tail_sign": "f c n hn",
    "optimizer_parity": "L",
    "optimizer_constant": "L hL",
    "pam_optimizer_parity": "c gap factors",
    "pam_optimizer_constant": "c he gap factors",
    "bellman_attainment": "G F ht next v",
    "tail_bellman": "G F N ht next hw hm n hn v",
    "witness_stochastic": "",
    "witness_reversible": "",
    "words_exact": "l",
    "literal_likelihood": "a n",
    "alternating_winners": "m a",
}

header = """import Mathlib

/-! Independent Palomar challenge. It imports no local proof module.
The deliberate placeholders below are the ONLY unfinished proofs in this file.
The solution and all development files have complete draft proof terms;
no Lean compilation, comparator execution or kernel verification is claimed. -/
noncomputable section
open scoped BigOperators Topology Matrix Pointwise
open Filter

namespace IntegerPAM
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
-- BEGIN INDEPENDENT DEFINITIONS
"""
challenge = header + "\n\n".join(d for _, _, d in DEFINITIONS)
challenge += "\n-- END INDEPENDENT DEFINITIONS\nend IntegerPAM\n\n"
common = "namespace IntegerPAMChallenge\nopen IntegerPAM\nvariable {ι : Type*} [Fintype ι] [DecidableEq ι]\n\n"
challenge += common
solution = "import IntegerPAM.Main\n\nnoncomputable section\nopen scoped BigOperators\n" + common
for name, args in SELECTED.items():
    signature = THEOREMS[name]
    challenge += signature + " := by\n  sorry\n\n"
    solution += signature + " := by\n  exact IntegerPAM." + name + (" "+args if args else "") + "\n\n"
challenge += "end IntegerPAMChallenge\n"
solution += "end IntegerPAMChallenge\n"
comparator = {"challenge_module": "IntegerPAM.Challenge", "solution_module": "IntegerPAM.Solution",
              "theorem_names": ["IntegerPAMChallenge."+name for name in SELECTED],
              "definition_names": ["IntegerPAM."+name for kind, name, _ in DEFINITIONS if kind in ("def", "abbrev")],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
outputs = {"Challenge.lean": challenge, "Solution.lean": solution,
           "comparator.json": json.dumps(comparator, indent=2)+"\n"}
folder = ROOT/"palomar"/"IntegerPAM"
for name, text in outputs.items():
    target = folder/name
    if "--check" in sys.argv:
        assert target.read_text() == text, name+" is stale"
    else:
        target.write_text(text)
print(f"{'Checked' if '--check' in sys.argv else 'Wrote'} {len(SELECTED)} exact signatures and {len(DEFINITIONS)} independent definitions.")
