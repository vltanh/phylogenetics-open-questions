module
public meta import Lean.Elab.Command
import all PairedMetricRooting.Ballot
import all PairedMetricRooting.Contrast
import all PairedMetricRooting.Defs
import all PairedMetricRooting.Main
import all PairedMetricRooting.Minimax
import all PairedMetricRooting.Nearest
import all PairedMetricRooting.PairBound
import all PairedMetricRooting.Pool
import all PairedMetricRooting.Product
import all PairedMetricRooting.Ranking
import all PairedMetricRooting.Risk
import all PairedMetricRooting.Tail
import all PairedMetricRooting.Tolerance
import all PairedMetricRooting.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`PairedMetricRooting.Ballot, `PairedMetricRooting.Contrast, `PairedMetricRooting.Defs, `PairedMetricRooting.Main, `PairedMetricRooting.Minimax, `PairedMetricRooting.Nearest, `PairedMetricRooting.PairBound, `PairedMetricRooting.Pool, `PairedMetricRooting.Product, `PairedMetricRooting.Ranking, `PairedMetricRooting.Risk, `PairedMetricRooting.Tail, `PairedMetricRooting.Tolerance, `PairedMetricRooting.Solution]
  let required : List Name := [`PairedMetricRootingChallenge.contrast_by_sister, `PairedMetricRootingChallenge.rate_preimage_width, `PairedMetricRootingChallenge.paired_atom, `PairedMetricRootingChallenge.gap_and_two_locus, `PairedMetricRootingChallenge.vote_certificate, `PairedMetricRootingChallenge.pooled_risk, `PairedMetricRootingChallenge.common_observation_risk, `PairedMetricRootingChallenge.three_root_prior, `PairedMetricRootingChallenge.realize_species_substitution_length, `PairedMetricRootingChallenge.nearest_one, `PairedMetricRootingChallenge.gap_mono, `PairedMetricRootingChallenge.one_pair, `PairedMetricRootingChallenge.pair_risk, `PairedMetricRootingChallenge.matching_vote, `PairedMetricRootingChallenge.paired_product, `PairedMetricRootingChallenge.triplet_risk, `PairedMetricRootingChallenge.uniform_risk, `PairedMetricRootingChallenge.path_length, `PairedMetricRootingChallenge.path_risk, `PairedMetricRootingChallenge.upper_frequency, `PairedMetricRootingChallenge.lower_frequency, `PairedMetricRootingChallenge.error_sandwich, `PairedMetricRootingChallenge.strict_triplet_ranking, `PairedMetricRootingChallenge.halving_step, `PairedMetricRootingChallenge.jc_distance_error]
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
