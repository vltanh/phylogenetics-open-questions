"""Generate the compared declarations from the proved Lean statements."""

from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
namespace = "MultisetPPS"
challenge_namespace = namespace + "Challenge"
definitions = (lean / namespace / "Defs.lean").read_text()
proofs = (lean / namespace / "Main.lean").read_text()
palomar = lean / "palomar" / namespace
arguments = {
    "path_nodup": "N hN p hp",
    "witness_bound": "N hN witnesses v hw",
    "row_capacity_iff": "requests supply",
    "transport_row": "P F hF e he a ha",
}
signatures = {
    name: f"theorem {name} {signature.rstrip()} := by\n"
    for name, signature in re.findall(r"^theorem (\w+) (.*?) := by\b", proofs, re.M | re.S)
}
assert signatures.keys() == arguments.keys()

prefix = f"\nnamespace {challenge_namespace}\n\nopen {namespace}\n\n"
suffix = f"\nend {challenge_namespace}\n"
challenge = "".join(signatures[name] + "  sorry\n\n" for name in arguments)
solution = "".join(
    signatures[name] + f"  exact {namespace}.{name} {args}\n\n"
    for name, args in arguments.items()
)
(palomar / "Challenge.lean").write_text(definitions + prefix + challenge.rstrip() + "\n" + suffix)
(palomar / "Solution.lean").write_text(
    f"module\n\npublic import {namespace}.Main\n\nset_option autoImplicit false\n\npublic section\n"
    + prefix + solution.rstrip() + "\n" + suffix
)
