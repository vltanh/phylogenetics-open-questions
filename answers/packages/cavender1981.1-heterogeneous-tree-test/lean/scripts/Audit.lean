module
public meta import Lean.Elab.Command
import all CavenderQuartet.Concentration
import all CavenderQuartet.Defs
import all CavenderQuartet.Detection
import all CavenderQuartet.Determinant
import all CavenderQuartet.Drift
import all CavenderQuartet.Laws
import all CavenderQuartet.Main
import all CavenderQuartet.Moments
import all CavenderQuartet.Overlap
import all CavenderQuartet.Saturation
import all CavenderQuartet.Score
import all CavenderQuartet.Sign
import all CavenderQuartet.Stationary
import all CavenderQuartet.Test
import all CavenderQuartet.Walsh
import all CavenderQuartet.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CavenderQuartet.Concentration, `CavenderQuartet.Defs, `CavenderQuartet.Detection, `CavenderQuartet.Determinant, `CavenderQuartet.Drift, `CavenderQuartet.Laws, `CavenderQuartet.Main, `CavenderQuartet.Moments, `CavenderQuartet.Overlap, `CavenderQuartet.Saturation, `CavenderQuartet.Score, `CavenderQuartet.Sign, `CavenderQuartet.Stationary, `CavenderQuartet.Test, `CavenderQuartet.Walsh, `CavenderQuartet.Solution]
  let required : List Name := [`CavenderQuartetChallenge.tree_cherry_bounds, `CavenderQuartetChallenge.stationary_bounds, `CavenderQuartetChallenge.stationary_law, `CavenderQuartetChallenge.variable_null, `CavenderQuartetChallenge.power_bound, `CavenderQuartetChallenge.cycle_moments, `CavenderQuartetChallenge.cycle_law, `CavenderQuartetChallenge.mixture_null, `CavenderQuartetChallenge.average_null, `CavenderQuartetChallenge.score_error, `CavenderQuartetChallenge.finite_test, `CavenderQuartetChallenge.detectable_witness, `CavenderQuartetChallenge.detectable_neighborhood, `CavenderQuartetChallenge.law_eq_of_moments_eq, `CavenderQuartetChallenge.matrix_determinant, `CavenderQuartetChallenge.overlap_witness, `CavenderQuartetChallenge.overlap_neighborhood, `CavenderQuartetChallenge.no_power_on_overlap, `CavenderQuartetChallenge.drift_law, `CavenderQuartetChallenge.displaced_law, `CavenderQuartetChallenge.pointwise_limit, `CavenderQuartetChallenge.saturated]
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
