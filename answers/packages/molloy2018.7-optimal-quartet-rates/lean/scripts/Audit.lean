module
public meta import Lean.Elab.Command
import all OptimalQuartetRates.Argmax
import all OptimalQuartetRates.Clock
import all OptimalQuartetRates.Compact
import all OptimalQuartetRates.Conserved
import all OptimalQuartetRates.Convex
import all OptimalQuartetRates.Defs
import all OptimalQuartetRates.Direct
import all OptimalQuartetRates.Height
import all OptimalQuartetRates.Linked
import all OptimalQuartetRates.Main
import all OptimalQuartetRates.Moments
import all OptimalQuartetRates.Short
import all OptimalQuartetRates.Swap
import all OptimalQuartetRates.Testing
import all OptimalQuartetRates.Tilt
import all OptimalQuartetRates.Upper
import all OptimalQuartetRates.Vote
import all OptimalQuartetRates.VoteDefs
import all OptimalQuartetRates.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`OptimalQuartetRates.Argmax, `OptimalQuartetRates.Clock, `OptimalQuartetRates.Compact, `OptimalQuartetRates.Conserved, `OptimalQuartetRates.Convex, `OptimalQuartetRates.Defs, `OptimalQuartetRates.Direct, `OptimalQuartetRates.Height, `OptimalQuartetRates.Linked, `OptimalQuartetRates.Main, `OptimalQuartetRates.Moments, `OptimalQuartetRates.Short, `OptimalQuartetRates.Swap, `OptimalQuartetRates.Testing, `OptimalQuartetRates.Tilt, `OptimalQuartetRates.Upper, `OptimalQuartetRates.Vote, `OptimalQuartetRates.VoteDefs, `OptimalQuartetRates.Solution]
  let required : List Name := [`OptimalQuartetRatesChallenge.pattern_classes, `OptimalQuartetRatesChallenge.split_signal, `OptimalQuartetRatesChallenge.fourth_simple, `OptimalQuartetRatesChallenge.swapped_affinity, `OptimalQuartetRatesChallenge.fourth_slope, `OptimalQuartetRatesChallenge.conserved_slopes, `OptimalQuartetRatesChallenge.rivalFormula, `OptimalQuartetRatesChallenge.rateControl, `OptimalQuartetRatesChallenge.upperFast, `OptimalQuartetRatesChallenge.upperSlow, `OptimalQuartetRatesChallenge.rateInterval, `OptimalQuartetRatesChallenge.exponentContinuous, `OptimalQuartetRatesChallenge.finiteMaximum, `OptimalQuartetRatesChallenge.conserved_expansion, `OptimalQuartetRatesChallenge.conserved_extension, `OptimalQuartetRatesChallenge.conserved_limit, `OptimalQuartetRatesChallenge.conserved_increasing, `OptimalQuartetRatesChallenge.rateDenominator_pos, `OptimalQuartetRatesChallenge.coefficient_pos, `OptimalQuartetRatesChallenge.exp_le_heightTerm, `OptimalQuartetRatesChallenge.heightTerm_pos, `OptimalQuartetRatesChallenge.heightTerm_hasDerivAt, `OptimalQuartetRatesChallenge.heightTerm_deriv_pos, `OptimalQuartetRatesChallenge.heightTerm_strictMono, `OptimalQuartetRatesChallenge.heightTerm_deriv_strictMono, `OptimalQuartetRatesChallenge.heightTerm_increases, `OptimalQuartetRatesChallenge.rateDenominator_hasDerivAt, `OptimalQuartetRatesChallenge.rateDenominator_continuous, `OptimalQuartetRatesChallenge.rateDenominator_deriv_strictMono, `OptimalQuartetRatesChallenge.rateDenominator_deriv_increases, `OptimalQuartetRatesChallenge.rateDenominator_convex, `OptimalQuartetRatesChallenge.rateDenominator_small, `OptimalQuartetRatesChallenge.rateDenominator_large, `OptimalQuartetRatesChallenge.rateDenominator_stationary, `OptimalQuartetRatesChallenge.coefficient_maximizer, `OptimalQuartetRatesChallenge.unique_short_edge_optimum, `OptimalQuartetRatesChallenge.optima_decrease, `OptimalQuartetRatesChallenge.coefficient_unimodal, `OptimalQuartetRatesChallenge.optimal_value_decreases, `OptimalQuartetRatesChallenge.scaled_exponent, `OptimalQuartetRatesChallenge.joint_short, `OptimalQuartetRatesChallenge.short_edge_limit, `OptimalQuartetRatesChallenge.high_rate_limit, `OptimalQuartetRatesChallenge.finite_edge_optima_converge, `OptimalQuartetRatesChallenge.common_component, `OptimalQuartetRatesChallenge.quadratic_affinity, `OptimalQuartetRatesChallenge.exact_oracle_bound, `OptimalQuartetRatesChallenge.linked_ceiling, `OptimalQuartetRatesChallenge.linked_projection, `OptimalQuartetRatesChallenge.linked_quadratic, `OptimalQuartetRatesChallenge.binary_lower, `OptimalQuartetRatesChallenge.test_upper, `OptimalQuartetRatesChallenge.product_affinity, `OptimalQuartetRatesChallenge.tilted_identity, `OptimalQuartetRatesChallenge.tilted_lower, `OptimalQuartetRatesChallenge.tilted_moment_lower, `OptimalQuartetRatesChallenge.tilt_limit, `OptimalQuartetRatesChallenge.conditionalGap, `OptimalQuartetRatesChallenge.clockPairs, `OptimalQuartetRatesChallenge.geneEndpointComparison, `OptimalQuartetRatesChallenge.swap_contrast, `OptimalQuartetRatesChallenge.word_contrast, `OptimalQuartetRatesChallenge.word_weight, `OptimalQuartetRatesChallenge.vote_contrast, `OptimalQuartetRatesChallenge.mixture_contrast, `OptimalQuartetRatesChallenge.win_bounds, `OptimalQuartetRatesChallenge.win_dominates, `OptimalQuartetRatesChallenge.win_pivotal, `OptimalQuartetRatesChallenge.vote_monotone, `OptimalQuartetRatesChallenge.vote_improves, `OptimalQuartetRatesChallenge.parsimony_advantage, `OptimalQuartetRatesChallenge.rate_replacement]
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
