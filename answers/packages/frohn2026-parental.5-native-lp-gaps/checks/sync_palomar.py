"""Generate the expected statements and wrappers for the verified Lean scope."""

from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
namespace = "NativeParsimonyLP"
challenge_namespace = namespace + "Challenge"
definitions = (lean / namespace / "Defs.lean").read_text()
proofs = (lean / namespace / "Main.lean").read_text()
palomar = lean / "palomar" / namespace
arguments = {
    "unrestricted_zero_gap": "",
    "pps_leaf_gadget_bound": "N S label p hp u v h leaf s M hdiff hparents hinternal hout hleaf hlabel hs hu hv",
    "sps_leaf_gadget_bound": "N S label p hp u v h leaf s M hdiff hparents hretic he hf hout hleaf htree hlabel hs hu hv",
}
pattern = r"^theorem (\w+)(.*?) :=(?: by\b|\n)"
signatures = {
    name: f"theorem {name}{signature.rstrip()} := by\n"
    for name, signature in re.findall(pattern, proofs, re.M | re.S)
}
assert signatures.keys() == arguments.keys()

prefix = f"\nnamespace {challenge_namespace}\n\nopen {namespace}\n\n"
suffix = f"\nend {challenge_namespace}\n"
challenge = "".join(signatures[name] + "  sorry\n\n" for name in arguments)
solution = "".join(
    signatures[name] + f"  exact {namespace}.{name} {args}".rstrip() + "\n\n"
    for name, args in arguments.items()
)
(palomar / "Challenge.lean").write_text(definitions + prefix + challenge.rstrip() + "\n" + suffix)
(palomar / "Solution.lean").write_text(
    f"module\n\npublic import {namespace}.Main\n\nset_option autoImplicit false\n\npublic section\n"
    + prefix + solution.rstrip() + "\n" + suffix
)
