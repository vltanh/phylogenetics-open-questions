module

public meta import Lean.Elab.Command
import all ModelCov.Defs
import all ModelCov.Main
import all ModelCov.Solution

open Lean Elab Command
/- Fail the command if any declaration defined in the package or its Solution
uses an axiom outside Lean's standard logical foundations. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ModelCov).isPrefixOf m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        for ax in axioms do
          unless ax ∈ allowed do throwError "{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in ModelCov and its Solution."
