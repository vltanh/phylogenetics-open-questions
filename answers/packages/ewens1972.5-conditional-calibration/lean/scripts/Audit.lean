module
public meta import Lean.Elab.Command
import all LinkedNeutrality.Cells
import all LinkedNeutrality.Center
import all LinkedNeutrality.Complete
import all LinkedNeutrality.Condition
import all LinkedNeutrality.Defs
import all LinkedNeutrality.Envelope
import all LinkedNeutrality.Example
import all LinkedNeutrality.Founders
import all LinkedNeutrality.Mix
import all LinkedNeutrality.Models
import all LinkedNeutrality.Odds
import all LinkedNeutrality.Ranks
import all LinkedNeutrality.Rates
import all LinkedNeutrality.Robust
import all LinkedNeutrality.Sharp
import all LinkedNeutrality.Tilt
import all LinkedNeutrality.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`LinkedNeutrality.Cells, `LinkedNeutrality.Center, `LinkedNeutrality.Complete, `LinkedNeutrality.Condition, `LinkedNeutrality.Defs, `LinkedNeutrality.Envelope, `LinkedNeutrality.Example, `LinkedNeutrality.Founders, `LinkedNeutrality.Mix, `LinkedNeutrality.Models, `LinkedNeutrality.Odds, `LinkedNeutrality.Ranks, `LinkedNeutrality.Rates, `LinkedNeutrality.Robust, `LinkedNeutrality.Sharp, `LinkedNeutrality.Tilt, `LinkedNeutrality.Solution]
  let required : List Name := [`LinkedNeutralityChallenge.laws, `LinkedNeutralityChallenge.conditional_score, `LinkedNeutralityChallenge.sum_push, `LinkedNeutralityChallenge.push_law, `LinkedNeutralityChallenge.push_select, `LinkedNeutralityChallenge.mix_valid, `LinkedNeutralityChallenge.remove_common, `LinkedNeutralityChallenge.iid_law, `LinkedNeutralityChallenge.mixture_law, `LinkedNeutralityChallenge.forward, `LinkedNeutralityChallenge.weighted_tail, `LinkedNeutralityChallenge.conservative, `LinkedNeutralityChallenge.rank_count, `LinkedNeutralityChallenge.monte_carlo, `LinkedNeutralityChallenge.transform, `LinkedNeutralityChallenge.tight, `LinkedNeutralityChallenge.invert, `LinkedNeutralityChallenge.odds, `LinkedNeutralityChallenge.rate_paths, `LinkedNeutralityChallenge.factor_push, `LinkedNeutralityChallenge.factor_select, `LinkedNeutralityChallenge.optimum, `LinkedNeutralityChallenge.corrected, `LinkedNeutralityChallenge.power_guarantee, `LinkedNeutralityChallenge.complete_counts, `LinkedNeutralityChallenge.recombine, `LinkedNeutralityChallenge.mutate, `LinkedNeutralityChallenge.diagonal, `LinkedNeutralityChallenge.recover, `LinkedNeutralityChallenge.linked_complete, `LinkedNeutralityChallenge.inward, `LinkedNeutralityChallenge.center, `LinkedNeutralityChallenge.ewens_balance, `LinkedNeutralityChallenge.balance_bound, `LinkedNeutralityChallenge.balance_sharp, `LinkedNeutralityChallenge.base_value, `LinkedNeutralityChallenge.mutation_value, `LinkedNeutralityChallenge.crossing_value, `LinkedNeutralityChallenge.size_value, `LinkedNeutralityChallenge.dependence, `LinkedNeutralityChallenge.restricted_uniqueness, `LinkedNeutralityChallenge.best_balance, `LinkedNeutralityChallenge.rectangle_bound, `LinkedNeutralityChallenge.positive_event, `LinkedNeutralityChallenge.worst_case]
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
