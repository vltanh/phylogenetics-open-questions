module
public meta import Lean.Elab.Command
import all SparseSP.Approx
import all SparseSP.Blocks
import all SparseSP.Defs
import all SparseSP.Loss
import all SparseSP.Period
import all SparseSP.Score
import all SparseSP.Shape
import all SparseSP.Targets
import all SparseSP.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SparseSP.Approx, `SparseSP.Blocks, `SparseSP.Defs, `SparseSP.Loss, `SparseSP.Period, `SparseSP.Score, `SparseSP.Shape, `SparseSP.Targets, `SparseSP.Solution]
  let required : List Name := [`SparseSPChallenge.reset, `SparseSPChallenge.transfer, `SparseSPChallenge.extend_end, `SparseSPChallenge.slide, `SparseSPChallenge.run_period, `SparseSPChallenge.pack, `SparseSPChallenge.bounds, `SparseSPChallenge.identity, `SparseSPChallenge.ignore_base, `SparseSPChallenge.volume, `SparseSPChallenge.private_cost, `SparseSPChallenge.product_gap, `SparseSPChallenge.sum_pair, `SparseSPChallenge.lose, `SparseSPChallenge.mixture, `SparseSPChallenge.remove_self, `SparseSPChallenge.increment, `SparseSPChallenge.potential, `SparseSPChallenge.target, `SparseSPChallenge.round_one, `SparseSPChallenge.shared, `SparseSPChallenge.copies, `SparseSPChallenge.block, `SparseSPChallenge.reassemble, `SparseSPChallenge.normalize, `SparseSPChallenge.markers, `SparseSPChallenge.locations, `SparseSPChallenge.drop, `SparseSPChallenge.compare, `SparseSPChallenge.scheme, `SparseSPChallenge.quantize, `SparseSPChallenge.entries, `SparseSPChallenge.row_cover, `SparseSPChallenge.star, `SparseSPChallenge.gap_period, `SparseSPChallenge.slice, `SparseSPChallenge.band, `SparseSPChallenge.positions, `SparseSPChallenge.outliers, `SparseSPChallenge.guess]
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
