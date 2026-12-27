module

public meta import Lean.Elab.Command
import all InversionMoments
import all InversionMoments.Action
import all InversionMoments.Defs
import all InversionMoments.Design
import all InversionMoments.Distance
import all InversionMoments.EditDefs
import all InversionMoments.Eigen
import all InversionMoments.Gauge
import all InversionMoments.GaugeDefs
import all InversionMoments.Inference
import all InversionMoments.Interval
import all InversionMoments.Jump
import all InversionMoments.Orthogonal
import all InversionMoments.Path
import all InversionMoments.Perturbation
import all InversionMoments.Poisson
import all InversionMoments.Probabilities
import all InversionMoments.ProcessDefs
import all InversionMoments.Projection
import all InversionMoments.Quartets
import all InversionMoments.SecondCount
import all InversionMoments.SecondEdge
import all InversionMoments.SecondPath
import all InversionMoments.SecondStep
import all InversionMoments.SparseCount
import all InversionMoments.SparseDefs
import all InversionMoments.SparseEdits
import all InversionMoments.SparseLimit
import all InversionMoments.SparsePairs
import all InversionMoments.SparseReadings
import all InversionMoments.SparseRisk
import all InversionMoments.SparseRiskDefs
import all InversionMoments.SparseSigns
import all InversionMoments.Stability
import all InversionMoments.Transform
import all InversionMoments.VarianceDefs
import all InversionMoments.Weights
import all InversionMoments.Solution

/-! Kernel axiom audit. -/
open Lean Elab Command

elab "audit_inversion_moments" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`InversionMomentsChallenge.interval_character_average, `InversionMomentsChallenge.design_isUnit, `InversionMomentsChallenge.exposure_identifiable, `InversionMomentsChallenge.logarithmic_recovery_bound, `InversionMomentsChallenge.inversion_involutive, `InversionMomentsChallenge.order_preserved, `InversionMomentsChallenge.event_normalized, `InversionMomentsChallenge.cost_probability, `InversionMomentsChallenge.cost_order, `InversionMomentsChallenge.best_exists, `InversionMomentsChallenge.best_symmetric, `InversionMomentsChallenge.best_triangle, `InversionMomentsChallenge.best_positive, `InversionMomentsChallenge.poisson_normalized, `InversionMomentsChallenge.edge_mean, `InversionMomentsChallenge.path_moment, `InversionMomentsChallenge.reading_invariant, `InversionMomentsChallenge.orientation_good, `InversionMomentsChallenge.class_reconstruction, `InversionMomentsChallenge.total_reconstruction, `InversionMomentsChallenge.path_dft, `InversionMomentsChallenge.projection_error, `InversionMomentsChallenge.estimate_from_readings, `InversionMomentsChallenge.jump_bound, `InversionMomentsChallenge.path_variance, `InversionMomentsChallenge.quartet_recovery, `InversionMomentsChallenge.exposure_edge_error, `InversionMomentsChallenge.length_probability_error, `InversionMomentsChallenge.orbit_exists, `InversionMomentsChallenge.history_arms, `InversionMomentsChallenge.isolated_lower, `InversionMomentsChallenge.sparse_cost_bound, `InversionMomentsChallenge.conditional_crowds, `InversionMomentsChallenge.sparse_risk, `InversionMomentsChallenge.sparse_limit]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`InversionMoments).isPrefixOf m && m != `InversionMoments.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_inversion_moments
