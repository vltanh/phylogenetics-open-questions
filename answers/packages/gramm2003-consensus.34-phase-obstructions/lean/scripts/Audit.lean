module
public meta import Lean.Elab.Command
import all PhaseObstructions.Blocks
import all PhaseObstructions.Branch
import all PhaseObstructions.Criterion
import all PhaseObstructions.Defs
import all PhaseObstructions.Diameter
import all PhaseObstructions.Edges
import all PhaseObstructions.Extension
import all PhaseObstructions.Graph
import all PhaseObstructions.Main
import all PhaseObstructions.Parity
import all PhaseObstructions.Plain
import all PhaseObstructions.Plans
import all PhaseObstructions.Profiles
import all PhaseObstructions.Sample
import all PhaseObstructions.Search
import all PhaseObstructions.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`PhaseObstructions.Blocks, `PhaseObstructions.Branch, `PhaseObstructions.Criterion, `PhaseObstructions.Defs, `PhaseObstructions.Diameter, `PhaseObstructions.Edges, `PhaseObstructions.Extension, `PhaseObstructions.Graph, `PhaseObstructions.Main, `PhaseObstructions.Parity, `PhaseObstructions.Plain, `PhaseObstructions.Plans, `PhaseObstructions.Profiles, `PhaseObstructions.Sample, `PhaseObstructions.Search, `PhaseObstructions.Solution]
  let required : List Name := [`PhaseObstructionsChallenge.forced_criterion, `PhaseObstructionsChallenge.small_conflict, `PhaseObstructionsChallenge.plan_count, `PhaseObstructionsChallenge.budget_algorithm, `PhaseObstructionsChallenge.graph_restriction, `PhaseObstructionsChallenge.graph_repair, `PhaseObstructionsChallenge.solve_equations, `PhaseObstructionsChallenge.overlap_criterion, `PhaseObstructionsChallenge.minimal_bound, `PhaseObstructionsChallenge.row_budget]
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
