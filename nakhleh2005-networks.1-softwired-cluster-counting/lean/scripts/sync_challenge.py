#!/usr/bin/env python3
"""Synchronize independent Palomar definitions, exact signatures and audit source.

This program reads source text only. It never invokes Lean, Lake, Comparator or
NanoDa, and successful synchronization is not elaboration or kernel verification.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "SoftwiredCounting"
DEST = ROOT / "palomar" / "SoftwiredCounting"

# Module, theorem, exact ambient variables, arguments for the library theorem.
TARGETS = [
    ("Paths", "reaches_iff_desc",
     "variable {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool)",
     "G a q v l"),
    ("Counting", "exact_cluster_count",
     "variable {n m : ℕ} (G : EdgeData n m)", "G"),
    ("Counting", "root_inclusive_count",
     "variable {n m : ℕ} (G : EdgeData n m)", "G"),
    ("Structure", "acyclic",
     "variable {n m : ℕ} (G : EdgeData n m)", "G v"),
    ("Structure", "no_shortcut",
     "variable {n m : ℕ} (G : EdgeData n m)", "G huv huw hne"),
    ("Contraction", "contraction_preserves_cluster_family",
     "variable {W L : Type*} [DecidableEq W]", "R leaf x y hy hxy only leaf_kept C"),
    ("Reduction", "triangle_top_count",
     "variable {n m : ℕ} (H : EdgeData n m)", "H"),
    ("Reduction", "cluster_count_recovers_independent_sets",
     "variable {n m : ℕ} (H : EdgeData n m)", "H"),
]


def source(module):
    return (LIB / f"{module}.lean").read_text()


def between(text, start, stop):
    assert text.count(start) == 1, start
    tail = text.split(start, 1)[1]
    assert stop in tail, stop
    return tail.split(stop, 1)[0].strip()


def through(text, start, stop):
    assert text.count(start) == 1, start
    i = text.index(start)
    j = text.index(stop, i + len(start))
    return text[i:j].strip()


def signature(module, name):
    text = source(module)
    start = re.search(rf"^theorem {name}\b", text, re.M)
    assert start, (module, name)
    tail = text[start.start():]
    # A target may contain `let G := ...` in its statement. Match the outer
    # proof delimiter, which is the only assignment ending its source line.
    end = re.search(r" :=(?: by)?\n", tail)
    assert end, (module, name)
    return tail[:end.start()]


def independent_definitions():
    defs = between(source("Defs"), "-- BEGIN SHARED DEFINITIONS\n",
                   "-- END SHARED DEFINITIONS")
    arc = through(source("Structure"), "def Arc", "\ndef reticulate")
    contraction = through(source("Contraction"), "def contractedArc",
                          "\n@[simp] theorem collapse_kept")
    top_count = through(source("Amplification"), "def topCount", "\ndef lowerSum")
    triangle_weight = through(source("Amplification"), "def cutBit",
                              "\n/-- A Boolean triangle")
    assignments = through(source("Reduction"), "def independentAssignments",
                          "\ndef normalizeSpin")
    amplification = through(source("Reduction"), "def replicatedEdgeEquiv",
                            "\ntheorem cut_card_as_sum")
    return f"""-- BEGIN SHARED DEFINITIONS
namespace SoftwiredCounting

{defs}

section ArcDefinition
variable {{n m : ℕ}} (G : EdgeData n m)
{arc}
end ArcDefinition

section ContractionDefinitions
variable {{W L : Type*}} [DecidableEq W]
{contraction}
end ContractionDefinitions

end SoftwiredCounting

namespace SoftwiredAmplification
variable {{α : Type*}} [DecidableEq α]

{top_count}

{triangle_weight}

end SoftwiredAmplification

namespace SoftwiredCounting
open SoftwiredAmplification
variable {{n m : ℕ}} (H : EdgeData n m)

{assignments}

{amplification}

end SoftwiredCounting
-- END SHARED DEFINITIONS
"""


def strip_comments(text):
    """Remove nested Lean block comments and line comments for a token audit."""
    out = []
    i = depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "unclosed Lean block comment"
    return "".join(out)


def audit_source():
    names = []
    for module in ("Defs", "Paths", "Structure", "Contraction", "Counting",
                   "Amplification", "Reduction"):
        namespace = "SoftwiredAmplification" if module == "Amplification" else "SoftwiredCounting"
        pattern = r"^(?:@\[[^\n]+\]\s+)?(?:noncomputable\s+)?(?:def|abbrev|inductive|structure|theorem)\s+(\w+)"
        for name in re.findall(pattern, source(module), re.M):
            names.append(namespace + "." + name)
    names += ["SoftwiredCountingChallenge." + name for _, name, _, _ in TARGETS]
    assert len(names) == len(set(names))
    constants = ",\n".join("    ``" + name for name in names)
    return f"""module
public meta import Lean.Elab.Command
import all SoftwiredCounting.Main
import all SoftwiredCounting.Solution

/-! Optional enforcing axiom audit. Supplied source only; not executed. -/
open Lean Elab Command

elab "#auditSoftwiredCounting" : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names : List Name := [
{constants}]
  for n in names do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (fun ax => !allowed.contains ax) then
      throwError m!"Unexpected axioms for {{n}}: {{axs}}"
  logInfo m!"Checked {{names.length}} declarations; only standard axioms found."

#auditSoftwiredCounting
"""


def generated():
    challenge = """import Mathlib

/-! Independent Palomar challenge for the literal switching graph, cluster
count and one-query decoder. Only Mathlib is imported. The elementary endpoint
inequality copied below makes the explicitly constructed multigraph loopless;
no counting or graph-interpretation theorem is imported or assumed.
The eight target holes are intentional. Solution and the library have none.
This source package has not been compiled or kernel checked. -/

""" + independent_definitions()
    challenge += "\nnamespace SoftwiredCountingChallenge\nopen SoftwiredCounting SoftwiredAmplification\n"
    solution = """import SoftwiredCounting.Main

/-! The independent Challenge's exact statements, proved by the source-reviewed
library. No Challenge import and no additional axioms. Uncompiled draft. -/

namespace SoftwiredCountingChallenge
open SoftwiredCounting SoftwiredAmplification
"""
    for module, name, variables, args in TARGETS:
        header = signature(module, name)
        prefix = f"\nsection\n{variables}\n\n{header} := by\n"
        challenge += prefix + "  sorry\nend\n"
        solution += prefix + f"  exact SoftwiredCounting.{name} {args}\nend\n"
    challenge += "\nend SoftwiredCountingChallenge\n"
    solution += "\nend SoftwiredCountingChallenge\n"
    comparator = {
        "challenge_module": "SoftwiredCounting.Challenge",
        "solution_module": "SoftwiredCounting.Solution",
        "theorem_names": ["SoftwiredCountingChallenge." + name for _, name, _, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        DEST / "Challenge.lean": challenge,
        DEST / "Solution.lean": solution,
        DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit_source(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without writing")
    args = parser.parse_args()
    for path, text in generated().items():
        if args.check:
            assert path.read_text() == text, f"stale generated source: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    if args.check:
        forbidden = r"\b(sorry|admit|axiom|unsafe)\b"
        for path in [*LIB.glob("*.lean"), DEST / "Solution.lean"]:
            assert not re.search(forbidden, strip_comments(path.read_text())), path
        challenge = strip_comments((DEST / "Challenge.lean").read_text())
        assert len(re.findall(r"\bsorry\b", challenge)) == len(TARGETS)
        assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
        solution = (DEST / "Solution.lean").read_text()
        assert "import SoftwiredCounting.Challenge" not in solution
        print(json.dumps({"source_alignment": "passed", "targets": len(TARGETS),
                          "solution_holes": 0, "new_axioms": 0,
                          "challenge_independent": True, "lean_compiled": False}, indent=2))
    else:
        print(f"Synchronized independent definitions, {len(TARGETS)} exact targets and audit source.")


if __name__ == "__main__":
    main()
