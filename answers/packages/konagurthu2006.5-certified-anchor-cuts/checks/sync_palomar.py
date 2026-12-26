"""Generate the Palomar interfaces from the proved theorem signatures."""

from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "AnchorCuts"
namespace = theory + "Challenge"
main = (lean / theory / "Main.lean").read_text()
statements = re.findall(r"^theorem (\w+)([\s\S]*? := by)\n", main, re.MULTILINE)
palomar = lean / "palomar" / theory
arguments = {
    "eraseProjectedReset": "s oLeft oRight eLeft eRight p q hLeft hRight",
    "eraseAllProjectedResets": "oLeft oRight eLeft eRight hLeft hRight columns previous",
    "conditionedPairSum": "opt avoid require native group h",
    "cutLowerBoundsPartition": "avoid require group bound hAvoid hRequire hGroup hCut",
    "strictAnchorForcing": "cost realizes opt incumbent pairBaseline outsideLoss hOpt hOutside hStrict",
    "partitionBlockRecurrence": "avoid require group S T hSubset hSame hDifferent",
    "differentPartnerMinimum": "cost best second forbidden hne hBest hSecond",
    "allRowAnchorScoreSplit": "opening extension left right anchor hFull",
    "independentBlockOptima": "(X := X) cost chosen hMin",
    "singletonStrictWitness": "",
}

for filename, dependency in (("Challenge", "Defs"), ("Solution", "Main")):
    declarations = []
    for name, signature in statements:
        proof = "sorry" if filename == "Challenge" else f"exact {theory}.{name} {arguments[name]}".rstrip()
        declarations.append(f"theorem {name}{signature}\n  {proof}")

    header = (
        f"module\n\npublic import {theory}.{dependency}\n\npublic section\n\n"
        f"set_option autoImplicit false\n\nopen scoped BigOperators\n"
        f"open {theory}\n\nnamespace {namespace}\n\nnoncomputable section\n\n"
    )
    (palomar / f"{filename}.lean").write_text(
        header + "\n\n".join(declarations) + f"\n\nend\n\nend {namespace}\n"
    )
