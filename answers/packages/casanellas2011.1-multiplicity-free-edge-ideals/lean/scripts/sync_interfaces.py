#!/usr/bin/env python3
"""Generate or statically check the independent Palomar interfaces.

Run from any directory:
  python lean/scripts/sync_interfaces.py
  python lean/scripts/sync_interfaces.py --check

The Solution copies the complete proof library; it imports only Mathlib.
The Challenge independently copies the exact shared definitions and eight
selected theorem signatures. Both copies use CompatibleEdgesChallenge, so
their inductive constants have the same fully qualified names. The original
library remains separately importable for the deferred axiom audit.

This is a text/schema check. It never invokes Lean, Lake, Comparator, or NanoDa.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / "palomar" / "CompatibleEdges"
MODULES = ("Defs", "Rows", "Moves", "Connectivity", "Flows", "Main")
SOURCE_NAMESPACE = "CompatibleEdges"
TARGET_NAMESPACE = "CompatibleEdgesChallenge"
TARGETS = (
    ("sameRows_iff_counts", "Lemma 2.1"),
    ("flow_leaf_correspondence", "Theorem 2.2"),
    ("flow_root_sum", "Corollary 2.3"),
    ("zero_root_iff_total", "Corollary 2.3"),
    ("colored_factorization_card", "Lemma 3.1"),
    ("exchange_sound", "Lemma 3.2"),
    ("tree_margin_iff_certificate", "Theorem 3.3"),
    ("flow_fiber_certificate", "Corollary 3.4"),
)
# Each context is copied literally from its source module. Keeping the same
# explicit/implicit section variables preserves the generalized theorem type.
GROUPS = (
    ("Rows", "RowEquivalence",
     "variable {I : Type z} {A : Type v} {a b c : I → A}",
     ("sameRows_iff_counts",)),
    ("Rows", "ColoredPermutations",
     "variable {I : Type z} {C : Type w} [DecidableEq I]",
     ("colored_factorization_card",)),
    ("Connectivity", "Connectivity",
     "variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}\n"
     "variable [Fintype I] [DecidableEq I]\n"
     "variable (cin : A → C) (cout : A → List C) (allowed : L → A → Prop)",
     ("tree_margin_iff_certificate",)),
    ("Flows", "Flows",
     "variable {G : Type v} [AddCommMonoid G]",
     ("flow_leaf_correspondence", "flow_root_sum", "zero_root_iff_total",
      "flow_fiber_certificate")),
    ("Main", "Soundness", "", ("exchange_sound",)),
)


def source(module: str) -> str:
    return (ROOT / SOURCE_NAMESPACE / f"{module}.lean").read_text()


def renamed(text: str) -> str:
    return re.sub(r"\bCompatibleEdges\b", TARGET_NAMESPACE, text)


def module_body(text: str) -> str:
    # The complete standalone file has one universe declaration. Module-local
    # repetitions are removed, along with imports already supplied by Mathlib.
    text = re.sub(r"(?m)^import [^\n]*\n", "", text)
    text = re.sub(r"(?m)^universe [^\n]*\n", "", text)
    return renamed(text.strip())


def theorem_header(text: str, name: str) -> str:
    matches = list(re.finditer(rf"(?m)^[ \t]*theorem {re.escape(name)}\b", text))
    if len(matches) != 1:
        raise ValueError(f"expected exactly one theorem {name}")
    start = matches[0].start()
    stop = text.find(":=", matches[0].end())
    if stop < 0:
        raise ValueError(f"missing proof delimiter for {name}")
    return renamed(text[start:stop].strip())


def swap_product_definition() -> str:
    text = source("Rows")
    start = text.index("def swapProduct ")
    stop = text.index("\n\n", start)
    return renamed(text[start:stop])


def expected_solution() -> str:
    header = (
        "import Mathlib\n\nuniverse u v w z\n\n"
        "/-! Compatible edge connectivity and its proofs. -/\n"
    )
    return header + "".join(
        f"\n-- BEGIN SOURCE MODULE {m}\n\n{module_body(source(m))}\n"
        for m in MODULES
    )


def expected_challenge() -> str:
    header = (
        "import Mathlib\n\nuniverse u v w z\n\n"
        "/-! Compatible edge connectivity targets. -/\n\n"
        "-- BEGIN SHARED DEFINITIONS\n"
    )
    text = header + module_body(source("Defs")) + "\n-- END SHARED DEFINITIONS\n"
    text += f"\nnamespace {TARGET_NAMESPACE}\n"
    for module, section, context, names in GROUPS:
        if context and context not in source(module):
            raise ValueError(f"source variable context changed in {module}/{section}")
        text += f"\nsection Palomar{section}\n"
        if context:
            text += context + "\n"
        if section == "ColoredPermutations":
            text += "\n" + swap_product_definition() + "\n"
        for name in names:
            text += "\n" + theorem_header(source(module), name) + " := by\n  sorry\n"
        text += f"\nend Palomar{section}\n"
    return text + f"\nend {TARGET_NAMESPACE}\n"


def expected_comparator() -> str:
    config = {
        "challenge_module": "CompatibleEdges.Challenge",
        "solution_module": "CompatibleEdges.Solution",
        "theorem_names": [f"{TARGET_NAMESPACE}.{name}" for name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return json.dumps(config, indent=2) + "\n"


def expected_audit() -> str:
    imports = "\n".join(f"import all CompatibleEdges.{m}" for m in MODULES)
    results = ",\n   ".join(
        f'("{label}", ``CompatibleEdges.{name}, ``CompatibleEdgesChallenge.{name})'
        for name, label in TARGETS
    )
    return f'''module

public meta import Lean.Elab.Command
{imports}
import all CompatibleEdges.Solution

/-!
# Deferred axiom audit

After building, run: lake env lean scripts/Audit.lean

It checks the six original proof modules, the independent Solution, and all
eight selected elementary targets. The paper's representation-theoretic and
commutative-algebra applications are not formalized by these targets.
The imports use import all so theorem proof values are visible to the audit.
-/

open Lean Elab Command

namespace CompatibleEdgesAudit

meta def targets : List (String × Name × Name) :=
  [{results}]

meta def permittedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut out : NameSet := {{}}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`CompatibleEdges).isPrefixOf m && m != `CompatibleEdges.Challenge then
      for c in d.constNames do
        out := out.insert c
  return out

elab "#auditCompatibleEdges" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (label, original, solution) in targets do
    for n in [original, solution] do
      let axioms ← liftCoreM <| collectAxioms n
      logInfo m!"{{label}}: {{n}}; axioms: {{axioms}}"
      if axioms.any (!permittedAxioms.contains ·) then
        bad := bad.push n
  let library := libraryConstants env
  for n in library do
    let axioms ← liftCoreM <| collectAxioms n
    if axioms.any (!permittedAxioms.contains ·) then
      bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Non-permitted axioms in: {{bad}}"
  logInfo m!"Checked {{library.size}} declarations; only permitted axioms found."

end CompatibleEdgesAudit

#auditCompatibleEdges
'''


def without_comments(text: str) -> str:
    # The current source has no nested comments; fail rather than silently
    # misclassify a future nested block. This scanner supports them nonetheless.
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            stop = text.find("\n", i)
            i = len(text) if stop < 0 else stop
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated comment")
    return "".join(out)


def static_checks() -> None:
    for module in MODULES:
        code = without_comments(source(module))
        if re.search(r"\b(sorry|admit|sorryAx|axiom)\b", code):
            raise ValueError(f"admission/custom axiom in proof module {module}")
    solution = (PACKAGE / "Solution.lean").read_text()
    if re.search(r"\b(sorry|admit|sorryAx|axiom)\b", without_comments(solution)):
        raise ValueError("admission/custom axiom in Solution")
    for filename in ("Challenge.lean", "Solution.lean"):
        imports = re.findall(r"(?m)^import (.+)$", (PACKAGE / filename).read_text())
        if imports != ["Mathlib"]:
            raise ValueError(f"unexpected import in {filename}: {imports}")
    challenge = (PACKAGE / "Challenge.lean").read_text()
    if len(re.findall(r"\bsorry\b", without_comments(challenge))) != len(TARGETS):
        raise ValueError("Challenge hole count differs from target count")
    declared = set(re.findall(r"(?m)^theorem (\w+)\b", challenge))
    if declared != {name for name, _ in TARGETS}:
        raise ValueError("Challenge theorem set differs from comparator targets")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    if manifest.get("name") != "CompatibleEdges":
        raise ValueError("wrong project name in dependency manifest")
    for package in manifest["packages"]:
        if package.get("type") == "git" and not re.fullmatch(r"[0-9a-f]{40}", package["rev"]):
            raise ValueError(f"unpinned dependency: {package['name']}")


def validate_metadata() -> None:
    import yaml
    import jsonschema

    schema = json.loads((ROOT / "scripts" / "formalization-v0.4.schema.json").read_text())
    metadata = yaml.safe_load((PACKAGE / "formalization.yaml").read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    declarations = {x["declaration"] for x in metadata["status"]["main_results"]}
    expected = {f"{TARGET_NAMESPACE}.{name}" for name, _ in TARGETS}
    if declarations != expected:
        raise ValueError("metadata main-result set differs from comparator targets")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="read-only check; never rewrite")
    args = parser.parse_args()
    outputs = {
        PACKAGE / "Challenge.lean": expected_challenge(),
        PACKAGE / "Solution.lean": expected_solution(),
        PACKAGE / "comparator.json": expected_comparator(),
        ROOT / "scripts" / "Audit.lean": expected_audit(),
    }
    stale = []
    for path, expected in outputs.items():
        if args.check:
            if not path.is_file() or path.read_text() != expected:
                stale.append(str(path.relative_to(ROOT)))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    if stale:
        raise SystemExit("stale interfaces: " + ", ".join(stale))
    static_checks()
    validate_metadata()
    print("PASS: 6 complete proof-module copies; 8 exact signatures and contexts;")
    print("      independent definitions; 8 intentional Challenge holes;")
    print("      no proof admissions/custom axioms; pinned dependency revisions;")
    print("      v0.4 metadata schema and target alignment.")
    print("The README describes proof verification.")


if __name__ == "__main__":
    main()
