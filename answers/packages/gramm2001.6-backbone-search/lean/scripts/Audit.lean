module

public meta import Lean.Elab.Command
import all BackboneSearch.Defs
import all BackboneSearch.Tree
import all BackboneSearch.Regions
import all BackboneSearch.State
import all BackboneSearch.Objectives
import all BackboneSearch.Minima
import all BackboneSearch.Projection
import all BackboneSearch.Counting
import all BackboneSearch.SearchSize
import all BackboneSearch.Private
import all BackboneSearch.Complete
import all BackboneSearch.Results
import all BackboneSearch.Solution

open Lean Elab Command
/- Fail the command if any declaration defined in the package or its Solution
uses an axiom outside Lean's standard logical foundations. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`BackboneSearch).isPrefixOf m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        for ax in axioms do
          unless ax ∈ allowed do throwError "{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in BackboneSearch and its Solution."
