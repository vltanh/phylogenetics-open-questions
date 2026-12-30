module
public meta import Lean.Elab.Command
import all QuartetBootstrap.Bounds
import all QuartetBootstrap.Centered
import all QuartetBootstrap.Certificate
import all QuartetBootstrap.Choice
import all QuartetBootstrap.Core
import all QuartetBootstrap.Defs
import all QuartetBootstrap.Enumeration
import all QuartetBootstrap.Fit
import all QuartetBootstrap.Inputs
import all QuartetBootstrap.Moments
import all QuartetBootstrap.Ols
import all QuartetBootstrap.Ordering
import all QuartetBootstrap.Printed
import all QuartetBootstrap.Ratio
import all QuartetBootstrap.Results
import all QuartetBootstrap.Rooted
import all QuartetBootstrap.Rows
import all QuartetBootstrap.Sound
import all QuartetBootstrap.Variance
import all QuartetBootstrap.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetBootstrap.Bounds, `QuartetBootstrap.Centered, `QuartetBootstrap.Certificate, `QuartetBootstrap.Choice, `QuartetBootstrap.Core, `QuartetBootstrap.Defs, `QuartetBootstrap.Enumeration, `QuartetBootstrap.Fit, `QuartetBootstrap.Inputs, `QuartetBootstrap.Moments, `QuartetBootstrap.Ols, `QuartetBootstrap.Ordering, `QuartetBootstrap.Printed, `QuartetBootstrap.Ratio, `QuartetBootstrap.Results, `QuartetBootstrap.Rooted, `QuartetBootstrap.Rows, `QuartetBootstrap.Sound, `QuartetBootstrap.Variance, `QuartetBootstrap.Solution]
  let required : List Name := [`QuartetBootstrapChallenge.signed_fit, `QuartetBootstrapChallenge.unique_signed_fit, `QuartetBootstrapChallenge.nonnegative_fit, `QuartetBootstrapChallenge.unique_optimal_fit, `QuartetBootstrapChallenge.metric_optimal_splits, `QuartetBootstrapChallenge.split_variance, `QuartetBootstrapChallenge.split_covariance, `QuartetBootstrapChallenge.topology_covariance, `QuartetBootstrapChallenge.historical_counts, `QuartetBootstrapChallenge.historical_unrestricted, `QuartetBootstrapChallenge.historical_sd_bounds, `QuartetBootstrapChallenge.rooted_design_injective, `QuartetBootstrapChallenge.rooted_normal_equations, `QuartetBootstrapChallenge.first_accept, `QuartetBootstrapChallenge.choice, `QuartetBootstrapChallenge.successful_law, `QuartetBootstrapChallenge.optional_dimension, `QuartetBootstrapChallenge.rounding_bound]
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
