"""Generate the challenge and solution imports from the Lean theorem signatures."""

from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "CoherentLogDet"
namespace = theory + "Challenge"
directory = lean / "palomar" / theory
source = (lean / theory / "Main.lean").read_text()
signatures = [declaration.split(" := by", 1)[0]
              for declaration in source.split("\ntheorem ")[1:]]
challenge = (
    f"import {theory}.Defs\n\nset_option autoImplicit false\n\n"
    f"namespace {namespace}\n\nopen {theory}\n\n"
    "variable {ι : Type} [Fintype ι] [DecidableEq ι]\n\n"
    + "\n\n".join(f"theorem {signature} := by\n  sorry" for signature in signatures)
    + f"\n\nend {namespace}\n"
)
(directory / "Challenge.lean").write_text(challenge)
(directory / "Solution.lean").write_text(f"import {theory}.Main\n")
