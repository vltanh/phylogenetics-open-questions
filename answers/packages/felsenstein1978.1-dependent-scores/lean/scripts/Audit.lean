module
public meta import Lean.Elab.Command
import all DependentScores.Average
import all DependentScores.Boundary
import all DependentScores.Compare
import all DependentScores.Corrector
import all DependentScores.Defs
import all DependentScores.Examples
import all DependentScores.Hidden
import all DependentScores.Limit
import all DependentScores.Moments
import all DependentScores.Path
import all DependentScores.Patterns
import all DependentScores.Process
import all DependentScores.Quartet
import all DependentScores.Strict
import all DependentScores.Support
import all DependentScores.Trees
import all DependentScores.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DependentScores.Average, `DependentScores.Boundary, `DependentScores.Compare, `DependentScores.Corrector, `DependentScores.Defs, `DependentScores.Examples, `DependentScores.Hidden, `DependentScores.Limit, `DependentScores.Moments, `DependentScores.Path, `DependentScores.Patterns, `DependentScores.Process, `DependentScores.Quartet, `DependentScores.Strict, `DependentScores.Support, `DependentScores.Trees, `DependentScores.Solution]
  let required : List Name := [`DependentScoresChallenge.corrector, `DependentScoresChallenge.cumulative, `DependentScoresChallenge.run_last, `DependentScoresChallenge.total_mean, `DependentScoresChallenge.second, `DependentScoresChallenge.fourth, `DependentScoresChallenge.strict_bound, `DependentScoresChallenge.quadratic_tail, `DependentScoresChallenge.boundary_lower, `DependentScoresChallenge.boundary_upper, `DependentScoresChallenge.boundary_prob, `DependentScoresChallenge.no_variance, `DependentScoresChallenge.strict_success, `DependentScoresChallenge.strict_loss, `DependentScoresChallenge.criterion, `DependentScoresChallenge.consistency, `DependentScoresChallenge.bridge, `DependentScoresChallenge.one_rival, `DependentScoresChallenge.sandwich, `DependentScoresChallenge.score_criterion, `DependentScoresChallenge.summable_risk, `DependentScoresChallenge.mixture, `DependentScoresChallenge.hidden_model, `DependentScoresChallenge.lift_poisson, `DependentScoresChallenge.hidden_consistency, `DependentScoresChallenge.quartet_min, `DependentScoresChallenge.quartet_scores, `DependentScoresChallenge.pair_law, `DependentScoresChallenge.support_gap, `DependentScoresChallenge.rival_gap, `DependentScoresChallenge.triple_scores, `DependentScoresChallenge.triple_law, `DependentScoresChallenge.multistate, `DependentScoresChallenge.reversal, `DependentScoresChallenge.one_change, `DependentScoresChallenge.penalty, `DependentScoresChallenge.history_gap, `DependentScoresChallenge.independent_bound, `DependentScoresChallenge.small_tree]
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
