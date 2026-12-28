"""Generate matching Palomar theorem signatures from the Lean draft."""

from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
text = (root / "GuardedBlocks/Main.lean").read_text()
palomar = root / "palomar/GuardedBlocks"
proof_args = {
    "linear_model": "L",
    "linear_adj_matching": "g",
    "dcj_model": "L hmatch",
    "score_lower": "M P value hvalue he ρ hρ hbound h",
    "score_attain": "M P value hvalue he hf hb",
    "all_optima": "M P value hvalue he hb ht hsym root hr hconn hpos h hoptimal",
    "exit_gap": "M P value hvalue he hb hx hsym root hr hconn λmin hλ hpos h hoff",
}
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end GuardedBlocksProof)",
                     re.M | re.S)
assert [m[2] for m in pattern.finditer(text)] == list(proof_args)
for target, imported in (("Challenge", "Defs"), ("Solution", "Main")):
    def body(match):
        proof = ("sorry" if target == "Challenge" else
                 f"exact GuardedBlocksProof.{match[2]} {proof_args[match[2]]}".rstrip())
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text).replace(
        "import GuardedBlocks.Defs",
        f"module\n\npublic import GuardedBlocks.{imported}\n\n@[expose] public section"
    ).replace("namespace GuardedBlocksProof", "namespace GuardedBlocksChallenge").replace(
        "end GuardedBlocksProof", "end GuardedBlocksChallenge")
    (palomar / f"{target}.lean").write_text(result)
