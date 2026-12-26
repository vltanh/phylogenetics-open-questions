"""Generate matching Palomar theorem signatures from the Lean draft."""

from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
text = (root / "ParityEvents/Main.lean").read_text()
palomar = root / "palomar/ParityEvents"
proof_args = {
    "observation_flip": "m w e hlen hdistinct h",
    "full_rank": "m hm",
    "additive_parities": "m hm j path h",
    "recover_counts": "m hm theta",
    "count_error": "m hm theta approx eps B heps happrox hbound",
    "separation_order": "",
    "inverse_conditioning": "",
}
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end ParityEventsProof)",
                     re.M | re.S)
assert [m[2] for m in pattern.finditer(text)] == list(proof_args)
for target, imported in (("Challenge", "Defs"), ("Solution", "Main")):
    def body(match):
        proof = ("sorry" if target == "Challenge" else
                 f"exact ParityEventsProof.{match[2]} {proof_args[match[2]]}".rstrip())
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text).replace(
        "import ParityEvents.Defs",
        f"module\n\npublic import ParityEvents.{imported}\n\n@[expose] public section"
    ).replace("namespace ParityEventsProof", "namespace ParityEventsChallenge").replace(
        "end ParityEventsProof", "end ParityEventsChallenge")
    (palomar / f"{target}.lean").write_text(result)
