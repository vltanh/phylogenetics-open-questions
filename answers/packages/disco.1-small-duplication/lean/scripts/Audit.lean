module
public meta import Lean.Elab.Command
import all DiscoSmallDuplication.Bias
import all DiscoSmallDuplication.BiasDefs
import all DiscoSmallDuplication.Common
import all DiscoSmallDuplication.CommonDefs
import all DiscoSmallDuplication.Core
import all DiscoSmallDuplication.Counts
import all DiscoSmallDuplication.Defs
import all DiscoSmallDuplication.Deterministic
import all DiscoSmallDuplication.Main
import all DiscoSmallDuplication.Rare
import all DiscoSmallDuplication.Risk
import all DiscoSmallDuplication.RootDefs
import all DiscoSmallDuplication.Scan
import all DiscoSmallDuplication.ScanDefs
import all DiscoSmallDuplication.Table
import all DiscoSmallDuplication.TieDefs
import all DiscoSmallDuplication.Ties
import all DiscoSmallDuplication.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DiscoSmallDuplication.Bias, `DiscoSmallDuplication.BiasDefs, `DiscoSmallDuplication.Common, `DiscoSmallDuplication.CommonDefs, `DiscoSmallDuplication.Core, `DiscoSmallDuplication.Counts, `DiscoSmallDuplication.Defs, `DiscoSmallDuplication.Deterministic, `DiscoSmallDuplication.Main, `DiscoSmallDuplication.Rare, `DiscoSmallDuplication.Risk, `DiscoSmallDuplication.RootDefs, `DiscoSmallDuplication.Scan, `DiscoSmallDuplication.ScanDefs, `DiscoSmallDuplication.Table, `DiscoSmallDuplication.TieDefs, `DiscoSmallDuplication.Ties, `DiscoSmallDuplication.Solution]
  let required : List Name := [`DiscoSmallDuplicationChallenge.vote_bound_by_single_species, `DiscoSmallDuplicationChallenge.margin_iff_rate_threshold, `DiscoSmallDuplicationChallenge.coupled_mean_bound, `DiscoSmallDuplicationChallenge.unique_score_maximizer, `DiscoSmallDuplicationChallenge.finite_locus_risk, `DiscoSmallDuplicationChallenge.centered_locus_moment, `DiscoSmallDuplicationChallenge.independent_locus_risk, `DiscoSmallDuplicationChallenge.eventual_dominance, `DiscoSmallDuplicationChallenge.iid_eventual_dominance, `DiscoSmallDuplicationChallenge.five_copy_counts, `DiscoSmallDuplicationChallenge.uniform_mother_counts, `DiscoSmallDuplicationChallenge.trueRoot_tally, `DiscoSmallDuplicationChallenge.internal_tally, `DiscoSmallDuplicationChallenge.allEdges_tally, `DiscoSmallDuplicationChallenge.coalescent_start, `DiscoSmallDuplicationChallenge.uniform_start, `DiscoSmallDuplicationChallenge.singleton_symmetry, `DiscoSmallDuplicationChallenge.ambiguity_tally, `DiscoSmallDuplicationChallenge.tie_coefficient, `DiscoSmallDuplicationChallenge.deterministic_separation, `DiscoSmallDuplicationChallenge.terminal_birth_tail, `DiscoSmallDuplicationChallenge.geometric_copy_moments, `DiscoSmallDuplicationChallenge.interior_birth_error, `DiscoSmallDuplicationChallenge.terminal_fifth_moment, `DiscoSmallDuplicationChallenge.four_species_fifth, `DiscoSmallDuplicationChallenge.loss_mark_error, `DiscoSmallDuplicationChallenge.conditional_loss_error, `DiscoSmallDuplicationChallenge.terminal_birth_coefficient, `DiscoSmallDuplicationChallenge.geometric_loss_error, `DiscoSmallDuplicationChallenge.interior_birth_expectation, `DiscoSmallDuplicationChallenge.pair_weight_identity, `DiscoSmallDuplicationChallenge.reversed_pair_weight_identity, `DiscoSmallDuplicationChallenge.bias_coefficients, `DiscoSmallDuplicationChallenge.reference_lower, `DiscoSmallDuplicationChallenge.positive_loss_gap, `DiscoSmallDuplicationChallenge.pair_cross_identity, `DiscoSmallDuplicationChallenge.reversed_pair_cross_identity, `DiscoSmallDuplicationChallenge.common_coefficients, `DiscoSmallDuplicationChallenge.common_lower, `DiscoSmallDuplicationChallenge.common_loss_gap, `DiscoSmallDuplicationChallenge.small_coefficient_lower, `DiscoSmallDuplicationChallenge.deterministic_loss_gap]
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
