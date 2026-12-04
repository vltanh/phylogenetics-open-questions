"""Generate matching Palomar theorem signatures from the Lean draft."""

from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
text = (root / "BackboneSplits/Main.lean").read_text()
palomar = root / "palomar/BackboneSplits"
proof_args = {
    "candidates_eq_union": "hB hA s",
    "candidates_exact": "hB hA hconnected hT",
    "width_bound": "hB hA hconnected hw",
    "simultaneous_hull": "hB hA F hF",
    "feasible_inside_hull": "hB hA hT hX hx hf",
    "projection_connected": "hB hS hcard hx hb hd",
    "fixed_edge_lower": "hB hA he hfixed",
    "dominates": "u v a b L hs ha hb",
}
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end BackboneSplitsProof)",
                     re.M | re.S)
assert [m[2] for m in pattern.finditer(text)] == list(proof_args)
for target, imported in (("Challenge", "Defs"), ("Solution", "Main")):
    def body(match):
        proof = ("sorry" if target == "Challenge" else
                 f"exact BackboneSplitsProof.{match[2]} {proof_args[match[2]]}")
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text).replace(
        "import BackboneSplits.Defs",
        f"module\n\npublic import BackboneSplits.{imported}\n\n@[expose] public section"
    ).replace("namespace BackboneSplitsProof", "namespace BackboneSplitsChallenge").replace(
        "end BackboneSplitsProof", "end BackboneSplitsChallenge")
    (palomar / f"{target}.lean").write_text(result)
