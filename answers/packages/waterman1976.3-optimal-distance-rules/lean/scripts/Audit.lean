module
public meta import Lean.Elab.Command
import all TreeChoice.Capacity
import all TreeChoice.Choice
import all TreeChoice.Coding
import all TreeChoice.Cross
import all TreeChoice.Decision
import all TreeChoice.Defs
import all TreeChoice.Historical
import all TreeChoice.Limits
import all TreeChoice.Minimum
import all TreeChoice.Parity
import all TreeChoice.Paths
import all TreeChoice.Patterns
import all TreeChoice.Quartet
import all TreeChoice.Scripts
import all TreeChoice.Sites
import all TreeChoice.Threshold
import all TreeChoice.Weighted
import all TreeChoice.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`TreeChoice.Capacity, `TreeChoice.Choice, `TreeChoice.Coding, `TreeChoice.Cross, `TreeChoice.Decision, `TreeChoice.Defs, `TreeChoice.Historical, `TreeChoice.Limits, `TreeChoice.Minimum, `TreeChoice.Parity, `TreeChoice.Paths, `TreeChoice.Patterns, `TreeChoice.Quartet, `TreeChoice.Scripts, `TreeChoice.Sites, `TreeChoice.Threshold, `TreeChoice.Weighted, `TreeChoice.Solution]
  let required : List Name := [`TreeChoiceChallenge.lengths, `TreeChoiceChallenge.reunion, `TreeChoiceChallenge.uniqueness, `TreeChoiceChallenge.sequential, `TreeChoiceChallenge.sellers, `TreeChoiceChallenge.nonadditive, `TreeChoiceChallenge.stability, `TreeChoiceChallenge.jc_inverse, `TreeChoiceChallenge.table_order, `TreeChoiceChallenge.choose_best, `TreeChoiceChallenge.sum_rule, `TreeChoiceChallenge.optimal, `TreeChoiceChallenge.full, `TreeChoiceChallenge.loss, `TreeChoiceChallenge.emulate, `TreeChoiceChallenge.finite_frontier, `TreeChoiceChallenge.finite_pool, `TreeChoiceChallenge.prune, `TreeChoiceChallenge.argmin, `TreeChoiceChallenge.same_minimum, `TreeChoiceChallenge.code_range, `TreeChoiceChallenge.code_metric, `TreeChoiceChallenge.decode, `TreeChoiceChallenge.maximal, `TreeChoiceChallenge.chamber, `TreeChoiceChallenge.representatives, `TreeChoiceChallenge.reduce, `TreeChoiceChallenge.best_choice, `TreeChoiceChallenge.pair_test, `TreeChoiceChallenge.capacity, `TreeChoiceChallenge.universal, `TreeChoiceChallenge.binary_metric, `TreeChoiceChallenge.positional, `TreeChoiceChallenge.complement, `TreeChoiceChallenge.conditional, `TreeChoiceChallenge.trade, `TreeChoiceChallenge.short_fiber, `TreeChoiceChallenge.even_score, `TreeChoiceChallenge.odd_score, `TreeChoiceChallenge.advantage, `TreeChoiceChallenge.second, `TreeChoiceChallenge.smooth, `TreeChoiceChallenge.parity, `TreeChoiceChallenge.four, `TreeChoiceChallenge.extra, `TreeChoiceChallenge.crossing, `TreeChoiceChallenge.shift, `TreeChoiceChallenge.longer, `TreeChoiceChallenge.threshold, `TreeChoiceChallenge.specific, `TreeChoiceChallenge.single, `TreeChoiceChallenge.flip]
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
