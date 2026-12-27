module
public meta import Lean.Elab.Command
import all UniversalFive.Asymptotic
import all UniversalFive.Balance
import all UniversalFive.Cherry
import all UniversalFive.Classification
import all UniversalFive.Cover
import all UniversalFive.Defs
import all UniversalFive.Extension
import all UniversalFive.Fibres
import all UniversalFive.Graft
import all UniversalFive.Growth
import all UniversalFive.Insertion
import all UniversalFive.Metric
import all UniversalFive.Moment
import all UniversalFive.Quartets
import all UniversalFive.Replace
import all UniversalFive.Results
import all UniversalFive.Runs
import all UniversalFive.Scale
import all UniversalFive.Spine
import all UniversalFive.Upper
import all UniversalFive.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`UniversalFive.Asymptotic, `UniversalFive.Balance, `UniversalFive.Cherry, `UniversalFive.Classification, `UniversalFive.Cover, `UniversalFive.Defs, `UniversalFive.Extension, `UniversalFive.Fibres, `UniversalFive.Graft, `UniversalFive.Growth, `UniversalFive.Insertion, `UniversalFive.Metric, `UniversalFive.Moment, `UniversalFive.Quartets, `UniversalFive.Replace, `UniversalFive.Results, `UniversalFive.Runs, `UniversalFive.Scale, `UniversalFive.Spine, `UniversalFive.Upper, `UniversalFive.Solution]
  let required : List Name := [`UniversalFiveChallenge.restriction_upward, `UniversalFiveChallenge.gene_iff, `UniversalFiveChallenge.avoidance_iff, `UniversalFiveChallenge.listed_from_data, `UniversalFiveChallenge.first_from_data, `UniversalFiveChallenge.all_from_data, `UniversalFiveChallenge.classification_from_data, `UniversalFiveChallenge.terrace_from_data, `UniversalFiveChallenge.six_from_data, `UniversalFiveChallenge.incidence, `UniversalFiveChallenge.counting_lower, `UniversalFiveChallenge.scale_bound, `UniversalFiveChallenge.power_bound, `UniversalFiveChallenge.superpolynomial, `UniversalFiveChallenge.delannoy_le, `UniversalFiveChallenge.host_upper, `UniversalFiveChallenge.caterpillar_upper]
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
