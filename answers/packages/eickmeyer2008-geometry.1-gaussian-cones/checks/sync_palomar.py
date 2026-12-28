"""Write or check the generated Lean Comparator sources and the axiom audit."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / "lean"
NAMESPACE = "GaussianNJ"
MODULES = ("Main",)
TARGETS = {
    "qScore_apply", "reduce_apply", "four_taxon_complement_tie", "choiceCell_exists_unique",
    "choiceCell_pairwiseDisjoint", "choiceCell_measurable", "event_measurable",
    "event_exists_unique", "history_probability", "gaussian_distinct_score_tie_null",
    "gaussian_strict_to_weak",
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

header = (f"module\n\npublic import {NAMESPACE}.Defs\n\n@[expose] public section\n\n"
          f"set_option autoImplicit false\n\nopen MeasureTheory ProbabilityTheory\n\nnamespace {NAMESPACE}\n\nopen scoped BigOperators\n\n")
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
        path.parent.mkdir(exist_ok=True)
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path.relative_to(LEAN)}")
print("Comparator sources and axiom audit match the proved interfaces")
