"""Sync the standalone Challenge and its library-delegating Solution."""

from pathlib import Path
from re import sub

base = Path(__file__).resolve().parents[1] / "lean"
definitions = (base / "NearPerfect/Defs.lean").read_text()
source = (base / "NearPerfect/Main.lean").read_text()
theorems = source.split("namespace NearPerfect\n\n", 1)[1].rsplit("\nend NearPerfect", 1)[0]
palomar = base / "palomar/NearPerfect"
challenge = definitions.replace("namespace NearPerfect\n", "namespace NearPerfectChallenge\n")
challenge = challenge.replace("end NearPerfect\n", "\n" + theorems + "\nend NearPerfectChallenge\n")
(palomar / "Challenge.lean").write_text(challenge)
solution = """module

public import NearPerfect.Main

@[expose] public section

namespace NearPerfectChallenge

open NearPerfect

"""
targets = {
    "refinement_iff_budget": "hn P E q",
    "normalize_labels": "E T hT",
    "state_tree_replacement": "hl p hp T taxon",
    "bounded_witness": "hn Q R d hR hr hd hQ",
    "bounded_moves": "P Q E b R support refines hr W",
    "witness_search_iff_budget": "hn P E q b support choose valid",
}
bodies = iter(f"exact NearPerfect.{name} {args}" for name, args in targets.items())
proofs = sub(r"\bsorry\b", lambda _: next(bodies), theorems)
(palomar / "Solution.lean").write_text(solution + proofs + "\nend NearPerfectChallenge\n")
