module
public meta import Lean.Elab.Command
import all SnpOracleNoise.Calibrate
import all SnpOracleNoise.Cap
import all SnpOracleNoise.Defs
import all SnpOracleNoise.FilterMass
import all SnpOracleNoise.Finite
import all SnpOracleNoise.Interval
import all SnpOracleNoise.Laws
import all SnpOracleNoise.Main
import all SnpOracleNoise.Models
import all SnpOracleNoise.Raw
import all SnpOracleNoise.Reset
import all SnpOracleNoise.Rule
import all SnpOracleNoise.Signs
import all SnpOracleNoise.Testing
import all SnpOracleNoise.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SnpOracleNoise.Calibrate, `SnpOracleNoise.Cap, `SnpOracleNoise.Defs, `SnpOracleNoise.FilterMass, `SnpOracleNoise.Finite, `SnpOracleNoise.Interval, `SnpOracleNoise.Laws, `SnpOracleNoise.Main, `SnpOracleNoise.Models, `SnpOracleNoise.Raw, `SnpOracleNoise.Reset, `SnpOracleNoise.Rule, `SnpOracleNoise.Signs, `SnpOracleNoise.Testing, `SnpOracleNoise.Solution]
  let required : List Name := [`SnpOracleNoiseChallenge.acceptance_overlap, `SnpOracleNoiseChallenge.reset_probabilities, `SnpOracleNoiseChallenge.raw_normalized, `SnpOracleNoiseChallenge.snp_range, `SnpOracleNoiseChallenge.observed_law, `SnpOracleNoiseChallenge.exact_cap, `SnpOracleNoiseChallenge.arbitrarily_small_noise, `SnpOracleNoiseChallenge.sharp_margin, `SnpOracleNoiseChallenge.raw_variation, `SnpOracleNoiseChallenge.overlap, `SnpOracleNoiseChallenge.normalized, `SnpOracleNoiseChallenge.productsTV, `SnpOracleNoiseChallenge.testing_overlap, `SnpOracleNoiseChallenge.testing_bound, `SnpOracleNoiseChallenge.finite_branch_exact, `SnpOracleNoiseChallenge.finite_branch_pair, `SnpOracleNoiseChallenge.recover_filter, `SnpOracleNoiseChallenge.two_change_bound, `SnpOracleNoiseChallenge.frequency_control, `SnpOracleNoiseChallenge.separation_by_contrast, `SnpOracleNoiseChallenge.robust_contrast, `SnpOracleNoiseChallenge.polynomial_bound, `SnpOracleNoiseChallenge.sign_sample_bound, `SnpOracleNoiseChallenge.eventually_guarded, `SnpOracleNoiseChallenge.consistent_decision, `SnpOracleNoiseChallenge.no_positive_cap, `SnpOracleNoiseChallenge.finite_branch_risk]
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
