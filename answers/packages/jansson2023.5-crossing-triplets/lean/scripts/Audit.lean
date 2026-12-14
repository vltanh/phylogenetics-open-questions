module
public meta import Lean.Elab.Command
import all CladeTriplets.Arithmetic
import all CladeTriplets.Boxes
import all CladeTriplets.Comb
import all CladeTriplets.Covers
import all CladeTriplets.Defs
import all CladeTriplets.Dense
import all CladeTriplets.Intervals
import all CladeTriplets.Inversions
import all CladeTriplets.Moments
import all CladeTriplets.Overlay
import all CladeTriplets.Paths
import all CladeTriplets.Patterns
import all CladeTriplets.Profile
import all CladeTriplets.Readout
import all CladeTriplets.Results
import all CladeTriplets.Reverse
import all CladeTriplets.Sort
import all CladeTriplets.Sparse
import all CladeTriplets.Stops
import all CladeTriplets.Sweep
import all CladeTriplets.Telescoping
import all CladeTriplets.Work
import all CladeTriplets.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CladeTriplets.Arithmetic, `CladeTriplets.Boxes, `CladeTriplets.Comb, `CladeTriplets.Covers, `CladeTriplets.Defs, `CladeTriplets.Dense, `CladeTriplets.Intervals, `CladeTriplets.Inversions, `CladeTriplets.Moments, `CladeTriplets.Overlay, `CladeTriplets.Paths, `CladeTriplets.Patterns, `CladeTriplets.Profile, `CladeTriplets.Readout, `CladeTriplets.Results, `CladeTriplets.Reverse, `CladeTriplets.Sort, `CladeTriplets.Sparse, `CladeTriplets.Stops, `CladeTriplets.Sweep, `CladeTriplets.Telescoping, `CladeTriplets.Work, `CladeTriplets.Solution]
  let required : List Name := [`CladeTripletsChallenge.same_dense, `CladeTripletsChallenge.opposite_sparse, `CladeTripletsChallenge.same_sparse, `CladeTripletsChallenge.child_moments, `CladeTripletsChallenge.carried_or_path, `CladeTripletsChallenge.path_work, `CladeTripletsChallenge.sparse_distance, `CladeTripletsChallenge.inversion_reduction, `CladeTripletsChallenge.path_work_sharp, `CladeTripletsChallenge.comb_exists, `CladeTripletsChallenge.comb_distance, `CladeTripletsChallenge.inversion_stable, `CladeTripletsChallenge.sweep_step, `CladeTripletsChallenge.append_cut, `CladeTripletsChallenge.erase_gain, `CladeTripletsChallenge.scan_exists, `CladeTripletsChallenge.scan_work, `CladeTripletsChallenge.sweep_agree, `CladeTripletsChallenge.sweep_opp, `CladeTripletsChallenge.sweep_distance, `CladeTripletsChallenge.strip_arithmetic, `CladeTripletsChallenge.reverse_scan_exists]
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
