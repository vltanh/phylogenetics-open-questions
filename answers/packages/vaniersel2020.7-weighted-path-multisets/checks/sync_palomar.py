"""Write or check the generated Lean Comparator sources and the axiom audit."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / "lean"
NAMESPACE = "WeightedPaths"
MODULES = ("Fibre", "Certificates", "Bounds", "RouteChecks")
TARGETS = {
    "twiceInverse_readings", "readings_residual", "exact_theta_fibre", "exact_unique_theta_fibre",
    "theta_fibre_total", "theta_witness_rows", "theta_network", "witness_costs",
    "witness_positive", "witness_distinct", "theta_paths_present", "theta_route_lengths",
    "two_order_cost", "diamond_shrink", "diamond_strict_lower", "diamond_approaches",
    "face_support",
}

signatures = []
for module in MODULES:
    source = (LEAN / NAMESPACE / f"{module}.lean").read_text()
    signatures.extend(signature for signature in re.findall(r"^theorem ([\s\S]+?) :=(?: by)?\n", source, re.MULTILINE)
                      if signature.split()[0] in TARGETS)
assert {signature.split()[0] for signature in signatures} == TARGETS
names = [f"{NAMESPACE}.{signature.split()[0]}" for signature in signatures]
assert len(set(names)) == len(names)
assert all("theorem " not in signature for signature in signatures)

header = (f"module\n\npublic import {NAMESPACE}.Defs\n\n@[expose] public noncomputable section\n\n"
          f"set_option autoImplicit false\n\nnamespace {NAMESPACE}\n\nopen scoped Classical BigOperators\n\n")
stubs = [f"theorem {signature} := by\n  sorry" for signature in signatures]
solution = f"module\n\npublic import {NAMESPACE}.Main\n"
config = {
    "challenge_module": f"{NAMESPACE}.Challenge",
    "solution_module": f"{NAMESPACE}.Solution",
    "theorem_names": names,
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
audit = f"import {NAMESPACE}.Solution\n\n" + "".join(f"#print axioms {name}\n" for name in names)

parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
palomar = LEAN / "palomar" / NAMESPACE
for path, contents in {
    palomar / "Challenge.lean": header + "\n\n".join(stubs) + f"\n\nend {NAMESPACE}\n",
    palomar / "Solution.lean": solution,
    palomar / "comparator.json": json.dumps(config, indent=2) + "\n",
    LEAN / "scripts/Audit.lean": audit,
}.items():
    if args.write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path.relative_to(LEAN)}")
print("Comparator sources and axiom audit match the proved interfaces")
