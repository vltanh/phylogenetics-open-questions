import Lean.Elab.Command
import TropicalLineSearch.Defs
import TropicalLineSearch.Main
import TropicalLineSearch.Solution

open Lean Elab Command

elab "#auditLibrary" : command => do
  let env ← getEnv
  let included : List Name := [
    `TropicalLineSearch.Defs,
    `TropicalLineSearch.Main,
    `TropicalLineSearch.Solution]
  let required : List Name := [
    `TropicalLineSearchChallenge.loss_expansion,
    `TropicalLineSearchChallenge.affine_dot,
    `TropicalLineSearchChallenge.affine_square,
    `TropicalLineSearchChallenge.affine_profile,
    `TropicalLineSearchChallenge.weighted_square_positive,
    `TropicalLineSearchChallenge.weighted_data_dichotomy,
    `TropicalLineSearchChallenge.zero_data_profile,
    `TropicalLineSearchChallenge.zero_data_positive_loss,
    `TropicalLineSearchChallenge.completed_square,
    `TropicalLineSearchChallenge.positive_scale_optimum,
    `TropicalLineSearchChallenge.unique_scale_optimum,
    `TropicalLineSearchChallenge.scale_invariance,
    `TropicalLineSearchChallenge.shift_obstruction,
    `TropicalLineSearchChallenge.normalized_positive,
    `TropicalLineSearchChallenge.normalized_upper,
    `TropicalLineSearchChallenge.normalized_attains,
    `TropicalLineSearchChallenge.threshold_bounds,
    `TropicalLineSearchChallenge.normalized_left,
    `TropicalLineSearchChallenge.normalized_right,
    `TropicalLineSearchChallenge.affine_regime,
    `TropicalLineSearchChallenge.raw_affine_regime,
    `TropicalLineSearchChallenge.max_three_point,
    `TropicalLineSearchChallenge.normalized_three_point,
    `TropicalLineSearchChallenge.ratio_hasDerivAt,
    `TropicalLineSearchChallenge.piece_optimum,
    `TropicalLineSearchChallenge.finite_piece_optimum,
    `TropicalLineSearchChallenge.quadratic_chord,
    `TropicalLineSearchChallenge.quadratic_nonneg_concave,
    `TropicalLineSearchChallenge.quadratic_vertex_identity,
    `TropicalLineSearchChallenge.quadratic_nonneg_vertex,
    `TropicalLineSearchChallenge.quadratic_nonneg_left,
    `TropicalLineSearchChallenge.quadratic_nonneg_right,
    `TropicalLineSearchChallenge.ratio_certificate,
    `TropicalLineSearchChallenge.certificate_global]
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

#auditLibrary
