module
public meta import Lean.Elab.Command
import all TraceDistortion.Barrier
import all TraceDistortion.Bounds
import all TraceDistortion.Cut
import all TraceDistortion.Defs
import all TraceDistortion.Forest
import all TraceDistortion.Reduction
import all TraceDistortion.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`TraceDistortion.Barrier, `TraceDistortion.Bounds, `TraceDistortion.Cut, `TraceDistortion.Defs, `TraceDistortion.Forest, `TraceDistortion.Reduction, `TraceDistortion.Solution]
  let required : List Name := [`TraceDistortionChallenge.threshold_count, `TraceDistortionChallenge.shift_count, `TraceDistortionChallenge.ordered_shift, `TraceDistortionChallenge.missed_weight, `TraceDistortionChallenge.gap_cap, `TraceDistortionChallenge.positive_part, `TraceDistortionChallenge.cut_optimum, `TraceDistortionChallenge.potential_bound, `TraceDistortionChallenge.shift_rounding, `TraceDistortionChallenge.finite_width, `TraceDistortionChallenge.mean_certificate, `TraceDistortionChallenge.length_certificate, `TraceDistortionChallenge.single_position, `TraceDistortionChallenge.forest_certificate, `TraceDistortionChallenge.raw_weight_barrier, `TraceDistortionChallenge.grid_order, `TraceDistortionChallenge.grid_score, `TraceDistortionChallenge.grid_total, `TraceDistortionChallenge.block_completeness, `TraceDistortionChallenge.block_soundness, `TraceDistortionChallenge.transfer_gap, `TraceDistortionChallenge.block_compatible, `TraceDistortionChallenge.mode_loss, `TraceDistortionChallenge.gap_separation]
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
