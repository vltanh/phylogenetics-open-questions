"""Generate matching Palomar theorem signatures from the Lean draft."""

from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
text = (root / "BreakpointSearch/Main.lean").read_text()
palomar = root / "palomar/BreakpointSearch"
proof_args = {
    "marker_deletion": "M a w z ha hsize hw hz",
    "unanimous_lift": "M a b w z ha hb hab hw hz",
    "improving_radius": "d R hR hbetter",
    "small_excess_certificate": "d R hR hsmall",
    "sharp_three_orders": "",
    "forest_exchange": "d R S F c groups hR hRS hF",
    "restricted_search_exact": "d R hR",
}
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end BreakpointSearchProof)",
                     re.M | re.S)
assert [m[2] for m in pattern.finditer(text)] == list(proof_args)
for target, imported in (("Challenge", "Defs"), ("Solution", "Main")):
    def body(match):
        proof = ("sorry" if target == "Challenge" else
                 f"exact BreakpointSearchProof.{match[2]} {proof_args[match[2]]}".rstrip())
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text).replace(
        "import BreakpointSearch.Defs",
        f"module\n\npublic import BreakpointSearch.{imported}\n\n@[expose] public section"
    ).replace("namespace BreakpointSearchProof", "namespace BreakpointSearchChallenge").replace(
        "end BreakpointSearchProof", "end BreakpointSearchChallenge")
    (palomar / f"{target}.lean").write_text(result)
