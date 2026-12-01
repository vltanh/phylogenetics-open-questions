#!/usr/bin/env python3
"""Generate/check the independent Challenge and full proof replay Solution.

Both target modules import only Mathlib.  The Solution repeats the development
under the Challenge namespace because Node and Walk are genuine inductive
types, whose separate copies cannot be identified by a mere theorem alias.
No Lean tool is invoked here.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Paths", "Witness", "Main"]
TARGETS = [
    ("coordinates_cover", "Grid-coordinate equivalence", "Paths"),
    ("advance_coordinates", "Literal grid-step interpretation", "Paths"),
    ("walk_potential", "Lemma 2.1: telescoping", "Paths"),
    ("phaseValue_bounds", "Lemma 2.1: phase bounds", "Paths"),
    ("global_step", "Lemma 2.1: global edge inequality", "Paths"),
    ("band_step", "Lemma 2.1: band edge inequality", "Paths"),
    ("globalPotential_bounds", "Lemma 2.1: potential range", "Paths"),
    ("score_full_upper", "Corollary 2.2: global bound", "Paths"),
    ("score_drift_upper", "Corollary 2.2: displacement bound", "Paths"),
    ("score_strip_upper", "Corollary 2.2: strip bound", "Paths"),
    ("witness_walk", "Lemma 3.1", "Witness"),
    ("exact_full", "Theorem 1.1: full optimum", "Main"),
    ("exact_band", "Theorem 1.1: best translated band", "Main"),
    ("exact_recovery_iff", "Corollary 3.2: full recovery", "Main"),
    ("target_iff", "Corollary 3.2: target equivalence", "Main"),
    ("minimum_span", "Corollary 3.2: least span", "Main"),
    ("retained_fraction_iff", "Corollary 3.2: fraction equivalence", "Main"),
    ("reciprocal_loss", "Corollary 3.3", "Main"),
]


def body(name):
    text = (ROOT / "BandLoss" / f"{name}.lean").read_text()
    return text.split("namespace BandLoss\n", 1)[1].rsplit("end BandLoss", 1)[0].strip()


def header(text, name):
    m = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
    if m is None:
        raise ValueError(f"missing theorem {name}")
    end = text.index(" := by", m.start())
    return text[m.start():end]


def products():
    pre = "import Mathlib\n\nnamespace BandLossChallenge\n\n"
    end = "\n\nend BandLossChallenge\n"
    challenge = pre + body("Defs") + "\n\n"
    for name, source, module in TARGETS:
        challenge += f"/-- {source}. Intentional independent target hole. -/\n"
        challenge += header(body(module), name) + " := by\n  sorry\n\n"
    challenge = challenge.rstrip() + end
    solution = pre + "\n\n".join(body(m) for m in MODULES) + end
    config = {
        "challenge_module": "BandLoss.Challenge",
        "solution_module": "BandLoss.Solution",
        "theorem_names": [f"BandLossChallenge.{n}" for n, _, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = """import Lean.Elab.Command
import BandLoss.Main
import BandLoss.Solution

"""
    audit += "".join(f"#print axioms BandLoss.{name}\n" for name, _, _ in TARGETS)
    audit += """
open Lean Elab Command

elab "#auditBandLoss" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`BandLoss).isPrefixOf moduleName && moduleName != `BandLoss.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditBandLoss
"""
    return {
        ROOT / "palomar/BandLoss/Challenge.lean": challenge,
        ROOT / "palomar/BandLoss/Solution.lean": solution,
        ROOT / "palomar/BandLoss/comparator.json": json.dumps(config, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
        ROOT / "scripts/targets.json": json.dumps([
            {"name": n, "paper": s, "module": m} for n, s, m in TARGETS], indent=2) + "\n",
    }


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    for path, content in products().items():
        if args.check:
            assert path.read_text() == content, f"out of sync: {path}"
        else:
            path.write_text(content)
    if args.check:
        proof_text = "\n".join(body(m) for m in MODULES)
        # Strip comments so prose such as 'axiom audit not run' is not a token.
        proof_text = re.sub(r"/\-.*?\-/", "", proof_text, flags=re.S)
        proof_text = re.sub(r"--[^\n]*", "", proof_text)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", proof_text)
        solution = (ROOT / "palomar/BandLoss/Solution.lean").read_text()
        challenge = (ROOT / "palomar/BandLoss/Challenge.lean").read_text()
        for name, _, _ in TARGETS:
            assert header(solution, name) == header(challenge, name)
        assert len(re.findall(r"(?m)^  sorry$", challenge)) == len(TARGETS)
        print(f"PASS: {len(TARGETS)} targets, exact definitions and proof replay; no proof admissions.")


if __name__ == "__main__":
    main()
