module

public meta import Lean.Elab.Command
import all Drift.Defs
import all Drift.Main
import all Drift.Solution

open Lean Elab Command
/- Fail the command if any declaration defined in the package or its Solution
uses an axiom outside Lean's standard logical foundations, except for the
recorded Gaussian limit and its Solution alias. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`Drift).isPrefixOf m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        let designatedOpen := c == ``Drift.gaussian_contrast || c == ``DriftChallenge.gaussian_contrast
        for ax in axioms do
          unless ax ∈ allowed || (ax == ``sorryAx && designatedOpen) do throwError "{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations, with one designated open theorem and its Solution alias."
