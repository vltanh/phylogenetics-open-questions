#!/usr/bin/env python3
"""Generate the standalone Challenge and matching Solution from the proof library.

The Challenge imports Mathlib only; all problem definitions are copied verbatim.
Run with --check to verify that the checked-in files match the source statements.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "MultistateLikelihood"
DEST = ROOT / "palomar" / "MultistateLikelihood"
FILES = {name: (LIB / f"{name}.lean").read_text() for name in ("Mixture", "Forest", "Main")}
DEFS = {
    "Mixture": ["bernoulliWeight", "mixture", "forced", "possible"],
    "Forest": ["cutGraph", "occupied", "occupiedCount", "Compatible", "componentMass",
               "forestProbability", "minimumBlocks", "resetKernel"],
    "Main": ["likelihood", "maximumLikelihood"],
}
TARGETS = ["likelihood_le_maximum", "likelihood_eq_maximum_iff",
           "maximumLikelihood_attained", "global_maximizer_iff"]


def definition(file, name):
    match = re.search(rf"^(?:noncomputable )?def {name}\b[^\n]*(?:\n(?!\n)[^\n]*)*", FILES[file], re.M)
    if match is None:
        raise ValueError(f"Definition not found: {file}.{name}")
    return match.group(0).rstrip()


def signature(name):
    match = re.search(rf"^theorem {name}\b[\s\S]*? := by", FILES["Main"], re.M)
    if match is None:
        raise ValueError(f"Theorem not found: {name}")
    return match.group(0)


imports = sorted(set(re.findall(r"^public import (Mathlib\.[^\n]+)", "\n".join(FILES.values()), re.M)))
challenge = "module\n\n" + "\n".join(f"public import {name}" for name in imports)
challenge += """

/-! # Complete multistate likelihood optimizer classification

This standalone problem uses actual graph connected components and an explicit
independent-cut, uniform-component-colour probability law. On trees this is the
standard random-cluster representation of the symmetric model (Casanellas and
Steel, 2017, Proposition 2). The published model-equivalence theorem is background;
it is not an axiom or a target of this submission. All target statements concern
the concrete law defined below. Only the target proofs are intentionally omitted.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace MultistateLikelihood
universe u
section MixtureDefinitions
variable {E : Type*} [Fintype E] [DecidableEq E]

"""
challenge += "\n\n".join(definition("Mixture", name) for name in DEFS["Mixture"])
challenge += "\n\nend MixtureDefinitions\n"
challenge += "\nattribute [local instance] Classical.propDecidable\n"
challenge += "variable {V : Type u} [Fintype V] [DecidableEq V]\n\n"
challenge += "\n\n".join(definition(file, name) for file in ("Forest", "Main") for name in DEFS[file])
challenge += "\n\nend MultistateLikelihood\n-- END SHARED DEFINITIONS\n"

common = """
namespace MultistateLikelihoodChallenge
universe u
open MultistateLikelihood
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] [DecidableEq V]

"""
challenge += common
challenge += "\n\n".join(signature(name) + "\n  sorry" for name in TARGETS)
challenge += "\n\nend MultistateLikelihoodChallenge\n"

solution = """module

public import MultistateLikelihood.Main

/-! The standalone Challenge's four statements, with exactly matching signatures. -/

@[expose] public section
noncomputable section
open Finset SimpleGraph
""" + common
solution += "\n\n".join(
    signature(name) + f"\n  exact MultistateLikelihood.{name} hr G L χ" +
    (" q hq" if name != "maximumLikelihood_attained" else "") for name in TARGETS)
solution += "\n\nend MultistateLikelihoodChallenge\n"

for filename, expected in (("Challenge.lean", challenge), ("Solution.lean", solution)):
    path = DEST / filename
    if "--check" in sys.argv:
        if not path.exists() or path.read_text() != expected:
            raise SystemExit(f"Out of date: {path.relative_to(ROOT)}")
    else:
        path.write_text(expected)
print("PASS: standalone definitions and target signatures match the proof library.")
