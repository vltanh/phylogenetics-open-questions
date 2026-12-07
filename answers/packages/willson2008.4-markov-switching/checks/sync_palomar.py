"""Regenerate the Comparator interfaces from the verified theorem signatures."""

from pathlib import Path
import re


lean = Path(__file__).resolve().parents[1] / "lean"
theory = "MarkovSwitching"
namespace = "MarkovSwitchingChallenge"
main = (lean / theory / "Main.lean").read_text()
directory = lean / "palomar" / theory
args = {
    "distinct_switches": "N hN hA hB f hf",
    "unique_cut_alignment": "N hN move f _hv hf",
    "parents_incomparable": "N hN hp hq hpq",
    "choose_all_arcs": "N hN u v",
    "expose_arc": "N hN e",
    "transition_support": "N eps hzero hone hhybrid s t",
}
signatures = re.findall(r"^theorem (\w+)([^=]*?(?:=(?! by)[^=]*?)*?) := by$", main, re.M | re.S)
assert {name for name, _ in signatures} == set(args)
for side, module in (("Challenge", "Defs"), ("Solution", "Main")):
    content = f"module\n\npublic import {theory}.{module}\n\npublic section\n\n"
    if side == "Challenge":
        content += "set_option warningAsError false\n\n"
    content += f"namespace {namespace}\n\nopen {theory}\n\n"
    for name, signature in signatures:
        proof = "by\n  sorry" if side == "Challenge" else f"\n  {theory}.{name} {args[name]}"
        content += f"theorem {name}{signature} := {proof}\n\n"
    content = content.replace(":= \n", ":=\n")
    content += f"end {namespace}\n"
    (directory / f"{side}.lean").write_text(content)
