module
public meta import Lean.Elab.Command
import all ArcChoices.Charge
import all ArcChoices.Clauses
import all ArcChoices.Defs
import all ArcChoices.Packing
import all ArcChoices.Relax
import all ArcChoices.Results
import all ArcChoices.Viable
import all ArcChoices.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ArcChoices.Charge, `ArcChoices.Clauses, `ArcChoices.Defs, `ArcChoices.Packing, `ArcChoices.Relax, `ArcChoices.Results, `ArcChoices.Viable, `ArcChoices.Solution]
  let required : List Name := [`ArcChoicesChallenge.viable_independent, `ArcChoicesChallenge.block_deficit, `ArcChoicesChallenge.clause_reduction, `ArcChoicesChallenge.component_budget, `ArcChoicesChallenge.component_choice_packing, `ArcChoicesChallenge.unary_deficit, `ArcChoicesChallenge.charge_bound, `ArcChoicesChallenge.packing_bound, `ArcChoicesChallenge.cover_decision, `ArcChoicesChallenge.relaxation, `ArcChoicesChallenge.charge_exponent]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
