module
public meta import Lean.Elab.Command
import all DoubleHits.Average
import all DoubleHits.Cases
import all DoubleHits.Conditional
import all DoubleHits.Defs
import all DoubleHits.Identify
import all DoubleHits.Limits
import all DoubleHits.Response
import all DoubleHits.Segments
import all DoubleHits.Short
import all DoubleHits.Tagged
import all DoubleHits.Turnover
import all DoubleHits.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DoubleHits.Average, `DoubleHits.Cases, `DoubleHits.Conditional, `DoubleHits.Defs, `DoubleHits.Identify, `DoubleHits.Limits, `DoubleHits.Response, `DoubleHits.Segments, `DoubleHits.Short, `DoubleHits.Tagged, `DoubleHits.Turnover, `DoubleHits.Solution]
  let required : List Name := [`DoubleHitsChallenge.changed_law, `DoubleHitsChallenge.seen_law, `DoubleHitsChallenge.reduce_step, `DoubleHitsChallenge.tag_total, `DoubleHitsChallenge.lag_probability, `DoubleHitsChallenge.short_values, `DoubleHitsChallenge.recover, `DoubleHitsChallenge.fresh, `DoubleHitsChallenge.frozen, `DoubleHitsChallenge.loss_probability, `DoubleHitsChallenge.condition_short, `DoubleHitsChallenge.forward, `DoubleHitsChallenge.pmf_exists, `DoubleHitsChallenge.bin_mean, `DoubleHitsChallenge.lump, `DoubleHitsChallenge.range_bound, `DoubleHitsChallenge.segment_zero, `DoubleHitsChallenge.segment_succ, `DoubleHitsChallenge.segment_mean, `DoubleHitsChallenge.average_loss, `DoubleHitsChallenge.feasible, `DoubleHitsChallenge.persistence, `DoubleHitsChallenge.static_ratio, `DoubleHitsChallenge.static_support, `DoubleHitsChallenge.projected, `DoubleHitsChallenge.suffices_rates, `DoubleHitsChallenge.equal_retention, `DoubleHitsChallenge.ambiguity, `DoubleHitsChallenge.pattern, `DoubleHitsChallenge.gap_inverse, `DoubleHitsChallenge.matrix]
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
