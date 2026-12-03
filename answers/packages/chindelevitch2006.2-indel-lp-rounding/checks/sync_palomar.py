"""Generate the independent Challenge and library-delegating Solution."""

from pathlib import Path
from re import sub

base = Path(__file__).resolve().parents[1] / "lean"
defs = (base / "IndelRounding/Defs.lean").read_text()
source = (base / "IndelRounding/Main.lean").read_text()
theorems = source.split("namespace IndelRounding\n\n", 1)[1].rsplit("\nend IndelRounding", 1)[0]
palomar = base / "palomar/IndelRounding"
challenge = defs.replace("namespace IndelRounding\n", "namespace IndelRoundingChallenge\n")
challenge = challenge.replace("end IndelRounding\n", "\n" + theorems + "\nend IndelRoundingChallenge\n")
(palomar / "Challenge.lean").write_text(challenge)
solution = """module

public import IndelRounding.Main

@[expose] public section

namespace IndelRoundingChallenge

open IndelRounding

"""
targets = {
    "printed_infeasible": "P i hi a b ha hb hd",
    "anchor_bound": "P Q hQ e he a i hBefore hA hB",
    "threshold_bound": "P hL Q hQ",
    "opening_only_bound": "P hS hB Q hQ",
    "symmetric_affine_bound": "P hS Q hQ",
    "gap_star_exists": "copies hCopies",
    "gap_star": "P hP",
    "repeated_gap_star": "P copies hCopies hP",
}
bodies = iter(f"exact IndelRounding.{name} {args}" for name, args in targets.items())
proofs = sub(r"\bsorry\b", lambda _: next(bodies), theorems)
(palomar / "Solution.lean").write_text(solution + proofs + "\nend IndelRoundingChallenge\n")
