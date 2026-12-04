"""Generate matching Palomar theorem signatures from the Lean draft."""

from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
text = (root / "LongEdgeParsimony/Main.lean").read_text()
palomar = root / "palomar/LongEdgeParsimony"
proof_args = {
    "guarded_scores": "T D L hValid",
    "boundary_identity": "T U",
    "private_endpoint_bound": "T E A hPrivate",
    "padded_scores": "T D L P step hPrime hOdd hStep hInject hValid",
    "forced_edges": "T D L hValid e J hEdge hSplit hUnique A hFit",
    "component_sum": "T D w parts hParts hNonconstant hDistinct hPositive",
}
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end LongEdgeParsimonyProof)",
                     re.M | re.S)
assert [m[2] for m in pattern.finditer(text)] == list(proof_args)
for target, imported in (("Challenge", "Defs"), ("Solution", "Main")):
    def body(match):
        proof = ("sorry" if target == "Challenge" else
                 f"exact LongEdgeParsimonyProof.{match[2]} {proof_args[match[2]]}".rstrip())
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text).replace(
        "import LongEdgeParsimony.Defs",
        f"module\n\npublic import LongEdgeParsimony.{imported}\n\n@[expose] public section"
    ).replace("namespace LongEdgeParsimonyProof", "namespace LongEdgeParsimonyChallenge").replace(
        "end LongEdgeParsimonyProof", "end LongEdgeParsimonyChallenge")
    (palomar / f"{target}.lean").write_text(result)
