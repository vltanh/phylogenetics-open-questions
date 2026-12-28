module
public meta import Lean.Elab.Command
import all SparseSplits.Bound
import all SparseSplits.Costs
import all SparseSplits.Cover
import all SparseSplits.Cut
import all SparseSplits.Data
import all SparseSplits.Design
import all SparseSplits.Discrete
import all SparseSplits.Ends
import all SparseSplits.Facts
import all SparseSplits.Frontier
import all SparseSplits.Graph
import all SparseSplits.Interior
import all SparseSplits.Local
import all SparseSplits.Main
import all SparseSplits.Model
import all SparseSplits.Needed
import all SparseSplits.Order
import all SparseSplits.Realize
import all SparseSplits.Recovery
import all SparseSplits.Repair
import all SparseSplits.Ring
import all SparseSplits.Robust
import all SparseSplits.Separator
import all SparseSplits.Sunlet
import all SparseSplits.Witness
import all SparseSplits.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SparseSplits.Bound, `SparseSplits.Costs, `SparseSplits.Cover, `SparseSplits.Cut, `SparseSplits.Data, `SparseSplits.Design, `SparseSplits.Discrete, `SparseSplits.Ends, `SparseSplits.Facts, `SparseSplits.Frontier, `SparseSplits.Graph, `SparseSplits.Interior, `SparseSplits.Local, `SparseSplits.Main, `SparseSplits.Model, `SparseSplits.Needed, `SparseSplits.Order, `SparseSplits.Realize, `SparseSplits.Recovery, `SparseSplits.Repair, `SparseSplits.Ring, `SparseSplits.Robust, `SparseSplits.Separator, `SparseSplits.Sunlet, `SparseSplits.Witness, `SparseSplits.Solution]
  let required : List Name := [`SparseSplitsChallenge.count_bound, `SparseSplitsChallenge.search_spec, `SparseSplitsChallenge.incompatible, `SparseSplitsChallenge.rigidity, `SparseSplitsChallenge.design, `SparseSplitsChallenge.lower, `SparseSplitsChallenge.pair_positions, `SparseSplitsChallenge.anchor_order, `SparseSplitsChallenge.certificateFacts, `SparseSplitsChallenge.substantial, `SparseSplitsChallenge.column_spec, `SparseSplitsChallenge.cell_spec, `SparseSplitsChallenge.sparseRecovery, `SparseSplitsChallenge.necessaryRecovery, `SparseSplitsChallenge.needed, `SparseSplitsChallenge.exists_pick, `SparseSplitsChallenge.split_iff_mutation, `SparseSplitsChallenge.shows_pendant, `SparseSplitsChallenge.coverage, `SparseSplitsChallenge.robustRecovery, `SparseSplitsChallenge.enumerated, `SparseSplitsChallenge.mutationPanel, `SparseSplitsChallenge.repairSpec, `SparseSplitsChallenge.bestSpec, `SparseSplitsChallenge.reachSpec, `SparseSplitsChallenge.radiusSpec, `SparseSplitsChallenge.ambiguity, `SparseSplitsChallenge.sunlet, `SparseSplitsChallenge.witnessTail]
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
