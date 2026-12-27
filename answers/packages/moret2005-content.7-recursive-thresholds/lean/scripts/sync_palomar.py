"""Generate matching Palomar theorem signatures from the Lean draft."""

from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
text = (root / "ThresholdSchedules/Main.lean").read_text()
palomar = root / "palomar/ThresholdSchedules"
proof_args = {
    "exact_threshold": "T hcard q",
    "diameter_trace": "hmid U S centers hS hab",
    "clique_trace": "hmid hK",
    "reachable_bound": "hmid U hU",
    "height_recurrence": "R cap h S hS",
    "ratios_approach_one": "c gap hc hgap",
    "size_reentry": "",
    "integral_embedding": "T hInt",
}
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end ThresholdSchedulesProof)",
                     re.M | re.S)
assert [m[2] for m in pattern.finditer(text)] == list(proof_args)
for target, imported in (("Challenge", "Defs"), ("Solution", "Main")):
    def body(match):
        proof = ("sorry" if target == "Challenge" else
                 f"exact ThresholdSchedulesProof.{match[2]} {proof_args[match[2]]}".rstrip())
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text).replace(
        "import ThresholdSchedules.Defs",
        f"module\n\npublic import ThresholdSchedules.{imported}\n\n@[expose] public section"
    ).replace("namespace ThresholdSchedulesProof", "namespace ThresholdSchedulesChallenge").replace(
        "end ThresholdSchedulesProof", "end ThresholdSchedulesChallenge")
    (palomar / f"{target}.lean").write_text(result)
