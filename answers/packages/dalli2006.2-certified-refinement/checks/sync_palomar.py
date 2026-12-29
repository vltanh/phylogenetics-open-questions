"""Generate the Palomar interfaces from the proved theorem signatures."""

from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "StrAlRefine"
namespace = theory + "Challenge"
main = (lean / theory / "Main.lean").read_text()
statements = re.findall(r"^theorem (\w+)([\s\S]*? := by)\n", main, re.MULTILINE)
palomar = lean / "palomar" / theory
arguments = {
    "monotoneOpening": "history move k",
    "commonSuffixState": "L R p q k hl hr _hleft _hright same move",
    "sufficientDepth": "L R path hp move k hk",
    "necessaryHistory": "L R hl hr k hk move hmove",
    "scoreSandwich": "base e k hnonneg",
    "boundedGain": "score optimistic incumbent winner hupper hwin",
    "strictTermination": "score",
}

for filename, dependency in (("Challenge", "Defs"), ("Solution", "Main")):
    declarations = []
    for name, signature in statements:
        proof = "sorry" if filename == "Challenge" else f"exact {theory}.{name} {arguments[name]}"
        declarations.append(f"theorem {name}{signature}\n  {proof}")

    header = (
        f"module\n\npublic import {theory}.{dependency}\n\npublic section\n\n"
        f"set_option autoImplicit false\n\nopen scoped BigOperators\n"
        f"open {theory}\n\nnamespace {namespace}\n\n"
    )
    (palomar / f"{filename}.lean").write_text(
        header + "\n\n".join(declarations) + f"\n\nend {namespace}\n"
    )
