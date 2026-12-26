module
public meta import Lean.Elab.Command
import all CalibratedInduced.Additive
import all CalibratedInduced.Calibration
import all CalibratedInduced.Colours
import all CalibratedInduced.Coverage
import all CalibratedInduced.Defs
import all CalibratedInduced.Dichotomy
import all CalibratedInduced.Finite
import all CalibratedInduced.JC
import all CalibratedInduced.Main
import all CalibratedInduced.Plurality
import all CalibratedInduced.Pooled
import all CalibratedInduced.Quartets
import all CalibratedInduced.Splits
import all CalibratedInduced.Witness
import all CalibratedInduced.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CalibratedInduced.Additive, `CalibratedInduced.Calibration, `CalibratedInduced.Colours, `CalibratedInduced.Coverage, `CalibratedInduced.Defs, `CalibratedInduced.Dichotomy, `CalibratedInduced.Finite, `CalibratedInduced.JC, `CalibratedInduced.Main, `CalibratedInduced.Plurality, `CalibratedInduced.Pooled, `CalibratedInduced.Quartets, `CalibratedInduced.Splits, `CalibratedInduced.Witness, `CalibratedInduced.Solution]
  let required : List Name := [`CalibratedInducedChallenge.additive_gap, `CalibratedInducedChallenge.exact_calibration, `CalibratedInducedChallenge.approximate_calibration, `CalibratedInducedChallenge.quartet_coverage, `CalibratedInducedChallenge.estimated_quartet_risk, `CalibratedInducedChallenge.fork_score, `CalibratedInducedChallenge.split_dichotomy, `CalibratedInducedChallenge.finite_sample, `CalibratedInducedChallenge.jc_informative_gap, `CalibratedInducedChallenge.quartet_mixture, `CalibratedInducedChallenge.plurality_gap, `CalibratedInducedChallenge.blended_mark_gap, `CalibratedInducedChallenge.plurality_mark_gap, `CalibratedInducedChallenge.multinomial_plurality_gap, `CalibratedInducedChallenge.pooled_coverage, `CalibratedInducedChallenge.pooled_gap, `CalibratedInducedChallenge.pooled_norm, `CalibratedInducedChallenge.pooled_robust, `CalibratedInducedChallenge.pooled_failure, `CalibratedInducedChallenge.raw_quartet_reversal, `CalibratedInducedChallenge.unknown_selection, `CalibratedInducedChallenge.split_deficit_from_orders, `CalibratedInducedChallenge.population_gap]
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
