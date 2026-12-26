module
public meta import Lean.Elab.Command
import all HomologyChoice.Benchmarks
import all HomologyChoice.Boundary
import all HomologyChoice.Candidates
import all HomologyChoice.Cut
import all HomologyChoice.Defs
import all HomologyChoice.Exchange
import all HomologyChoice.Labels
import all HomologyChoice.Matches
import all HomologyChoice.Measures
import all HomologyChoice.Menus
import all HomologyChoice.Power
import all HomologyChoice.Ranking
import all HomologyChoice.Support
import all HomologyChoice.Transfer
import all HomologyChoice.Worksheet
import all HomologyChoice.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`HomologyChoice.Benchmarks, `HomologyChoice.Boundary, `HomologyChoice.Candidates, `HomologyChoice.Cut, `HomologyChoice.Defs, `HomologyChoice.Exchange, `HomologyChoice.Labels, `HomologyChoice.Matches, `HomologyChoice.Measures, `HomologyChoice.Menus, `HomologyChoice.Power, `HomologyChoice.Ranking, `HomologyChoice.Support, `HomologyChoice.Transfer, `HomologyChoice.Worksheet, `HomologyChoice.Solution]
  let required : List Name := [`HomologyChoiceChallenge.cutoff, `HomologyChoiceChallenge.size_test, `HomologyChoiceChallenge.calibrate, `HomologyChoiceChallenge.optimal, `HomologyChoiceChallenge.equality, `HomologyChoiceChallenge.compatible, `HomologyChoiceChallenge.necessary, `HomologyChoiceChallenge.common_score, `HomologyChoiceChallenge.attainable, `HomologyChoiceChallenge.candidates, `HomologyChoiceChallenge.supporting, `HomologyChoiceChallenge.upper, `HomologyChoiceChallenge.envelope, `HomologyChoiceChallenge.compare_all, `HomologyChoiceChallenge.compare_pure, `HomologyChoiceChallenge.edge, `HomologyChoiceChallenge.sharp_gap, `HomologyChoiceChallenge.transfer, `HomologyChoiceChallenge.bit_laws, `HomologyChoiceChallenge.blend_value, `HomologyChoiceChallenge.blend_bound, `HomologyChoiceChallenge.oracle, `HomologyChoiceChallenge.joint_worst, `HomologyChoiceChallenge.completion, `HomologyChoiceChallenge.fraction_ratio, `HomologyChoiceChallenge.fraction_cost, `HomologyChoiceChallenge.rank_count, `HomologyChoiceChallenge.monte_carlo, `HomologyChoiceChallenge.per_query, `HomologyChoiceChallenge.errors_per_query, `HomologyChoiceChallenge.classified, `HomologyChoiceChallenge.pairwise, `HomologyChoiceChallenge.profile, `HomologyChoiceChallenge.architecture, `HomologyChoiceChallenge.denominator_reversal, `HomologyChoiceChallenge.blast_coverage, `HomologyChoiceChallenge.blast_deficit, `HomologyChoiceChallenge.very_coverage, `HomologyChoiceChallenge.very_deficit, `HomologyChoiceChallenge.ultra_coverage, `HomologyChoiceChallenge.ultra_deficit]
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
