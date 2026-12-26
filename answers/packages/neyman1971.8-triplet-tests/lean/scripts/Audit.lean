module
public meta import Lean.Elab.Command
import all PathAdequacy.Defs
import all PathAdequacy.Exchange
import all PathAdequacy.Fisher
import all PathAdequacy.Margins
import all PathAdequacy.Minors
import all PathAdequacy.Models
import all PathAdequacy.Prefix
import all PathAdequacy.Product
import all PathAdequacy.Ratio
import all PathAdequacy.Reset
import all PathAdequacy.Rows
import all PathAdequacy.Stats
import all PathAdequacy.Switch
import all PathAdequacy.Tests
import all PathAdequacy.Tilt
import all PathAdequacy.Validity
import all PathAdequacy.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`PathAdequacy.Defs, `PathAdequacy.Exchange, `PathAdequacy.Fisher, `PathAdequacy.Margins, `PathAdequacy.Minors, `PathAdequacy.Models, `PathAdequacy.Prefix, `PathAdequacy.Product, `PathAdequacy.Ratio, `PathAdequacy.Reset, `PathAdequacy.Rows, `PathAdequacy.Stats, `PathAdequacy.Switch, `PathAdequacy.Tests, `PathAdequacy.Tilt, `PathAdequacy.Validity, `PathAdequacy.Solution]
  let required : List Name := [`PathAdequacyChallenge.reset_law, `PathAdequacyChallenge.reset_mul, `PathAdequacyChallenge.sister_law, `PathAdequacyChallenge.triple_law, `PathAdequacyChallenge.distinct_law, `PathAdequacyChallenge.odds, `PathAdequacyChallenge.early, `PathAdequacyChallenge.uniform_mismatch, `PathAdequacyChallenge.path_balance, `PathAdequacyChallenge.geometric, `PathAdequacyChallenge.counterexample, `PathAdequacyChallenge.wag_excluded, `PathAdequacyChallenge.yang_comparisons, `PathAdequacyChallenge.tp_mul, `PathAdequacyChallenge.band_step, `PathAdequacyChallenge.path_tp, `PathAdequacyChallenge.pair_bound, `PathAdequacyChallenge.switched, `PathAdequacyChallenge.shifted, `PathAdequacyChallenge.edge_product, `PathAdequacyChallenge.elsewhere, `PathAdequacyChallenge.same_margins, `PathAdequacyChallenge.ratio_step, `PathAdequacyChallenge.compare_rows, `PathAdequacyChallenge.fisher_bound, `PathAdequacyChallenge.bino_bound, `PathAdequacyChallenge.weighted_step, `PathAdequacyChallenge.within_stratum, `PathAdequacyChallenge.tail_calibration, `PathAdequacyChallenge.tilt_valid, `PathAdequacyChallenge.markov, `PathAdequacyChallenge.optimum, `PathAdequacyChallenge.cut_identity, `PathAdequacyChallenge.extreme, `PathAdequacyChallenge.union_bound, `PathAdequacyChallenge.strata, `PathAdequacyChallenge.ordered_test]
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
