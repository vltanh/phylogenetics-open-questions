"""Generate matching Palomar theorem signatures from the Lean draft."""

from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
text = (root / "RareLandscape/Main.lean").read_text()
palomar = root / "palomar/RareLandscape"
proof_args = {
    "two_state_cost": "T d hd side g h",
    "mean_parsimony": "P T d hd",
    "shortest_polynomial": "P F T y B hB",
    "competitive_lengths": "P F T hs hx",
    "profile_expansion": "P F T hs hx",
    "total_length": "P F T hs hx t ht",
    "nni_tie": "P F T1 T2 hs hx a b hab",
}
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end RareLandscapeProof)",
                     re.M | re.S)
assert [m[2] for m in pattern.finditer(text)] == list(proof_args)
for target, imported in (("Challenge", "Defs"), ("Solution", "Main")):
    def body(match):
        proof = ("sorry" if target == "Challenge" else
                 f"exact RareLandscapeProof.{match[2]} {proof_args[match[2]]}".rstrip())
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text).replace(
        "import RareLandscape.Defs",
        f"module\n\npublic import RareLandscape.{imported}\n\n@[expose] public section"
    ).replace("namespace RareLandscapeProof", "namespace RareLandscapeChallenge").replace(
        "end RareLandscapeProof", "end RareLandscapeChallenge")
    (palomar / f"{target}.lean").write_text(result)
