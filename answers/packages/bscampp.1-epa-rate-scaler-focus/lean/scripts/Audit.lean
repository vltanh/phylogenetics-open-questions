module
public meta import Lean.Elab.Command
import all EPARateScalerFocus.Capped
import all EPARateScalerFocus.Defs
import all EPARateScalerFocus.Layout
import all EPARateScalerFocus.Main
import all EPARateScalerFocus.Optimum
import all EPARateScalerFocus.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`EPARateScalerFocus.Capped, `EPARateScalerFocus.Defs, `EPARateScalerFocus.Layout, `EPARateScalerFocus.Main, `EPARateScalerFocus.Optimum, `EPARateScalerFocus.Solution]
  let required : List Name := [`EPARateScalerFocusChallenge.scaler_index_relation, `EPARateScalerFocusChallenge.scaler_layout_agrees, `EPARateScalerFocusChallenge.scaler_shift_round_trip, `EPARateScalerFocusChallenge.exact_compensation, `EPARateScalerFocusChallenge.mixture_score_bounds, `EPARateScalerFocusChallenge.strict_rank_stability, `EPARateScalerFocusChallenge.effective_range, `EPARateScalerFocusChallenge.capped_log_bounds, `EPARateScalerFocusChallenge.capped_common_error, `EPARateScalerFocusChallenge.optimized_bounds, `EPARateScalerFocusChallenge.optimized_ranking, `EPARateScalerFocusChallenge.unknown_extension, `EPARateScalerFocusChallenge.capped_total_bounds, `EPARateScalerFocusChallenge.relative_cap]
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
