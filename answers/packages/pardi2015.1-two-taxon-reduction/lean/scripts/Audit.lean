import Lean.Elab.Command
import NelpPairs.Branches
import NelpPairs.Collision
import NelpPairs.Compress
import NelpPairs.Cut
import NelpPairs.CutTree
import NelpPairs.Defs
import NelpPairs.Depth
import NelpPairs.Disjoint
import NelpPairs.Expand
import NelpPairs.Extend
import NelpPairs.Forks
import NelpPairs.IntegerBound
import NelpPairs.IntegerOrder
import NelpPairs.IntegerPath
import NelpPairs.IntegerTransport
import NelpPairs.IntegerVertex
import NelpPairs.Iso
import NelpPairs.Maximal
import NelpPairs.Observe
import NelpPairs.Paths
import NelpPairs.Pruned
import NelpPairs.Rectangle
import NelpPairs.Reduce
import NelpPairs.Results
import NelpPairs.Rigidity
import NelpPairs.TwoLeaf
import NelpPairs.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`NelpPairs.Branches, `NelpPairs.Collision, `NelpPairs.Compress, `NelpPairs.Cut, `NelpPairs.CutTree, `NelpPairs.Defs, `NelpPairs.Depth, `NelpPairs.Disjoint, `NelpPairs.Expand, `NelpPairs.Extend, `NelpPairs.Forks, `NelpPairs.IntegerBound, `NelpPairs.IntegerOrder, `NelpPairs.IntegerPath, `NelpPairs.IntegerTransport, `NelpPairs.IntegerVertex, `NelpPairs.Iso, `NelpPairs.Maximal, `NelpPairs.Observe, `NelpPairs.Paths, `NelpPairs.Pruned, `NelpPairs.Rectangle, `NelpPairs.Reduce, `NelpPairs.Results, `NelpPairs.Rigidity, `NelpPairs.TwoLeaf, `NelpPairs.Solution]
  let required : List Name := [`NelpPairsChallenge.branch_retained, `NelpPairsChallenge.restriction_observation, `NelpPairsChallenge.nelp_detected_by_pairs, `NelpPairsChallenge.mixed_reduces_to_two, `NelpPairsChallenge.rectangular_rigidity, `NelpPairsChallenge.tree_side_distinguishes, `NelpPairsChallenge.integer_witness, `NelpPairsChallenge.simultaneous_maxima, `NelpPairsChallenge.integer_reweight, `NelpPairsChallenge.survives]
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
