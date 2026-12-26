module
public meta import Lean.Elab.Command
import all DiscoErrors.Certificate
import all DiscoErrors.Concat
import all DiscoErrors.Distance
import all DiscoErrors.Main
import all DiscoErrors.Marks
import all DiscoErrors.Model
import all DiscoErrors.Normalized
import all DiscoErrors.Path
import all DiscoErrors.Raw
import all DiscoErrors.Recovery
import all DiscoErrors.Reduce
import all DiscoErrors.Reroot
import all DiscoErrors.Variance
import all DiscoErrors.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DiscoErrors.Certificate, `DiscoErrors.Concat, `DiscoErrors.Distance, `DiscoErrors.Main, `DiscoErrors.Marks, `DiscoErrors.Model, `DiscoErrors.Normalized, `DiscoErrors.Path, `DiscoErrors.Raw, `DiscoErrors.Recovery, `DiscoErrors.Reduce, `DiscoErrors.Reroot, `DiscoErrors.Variance, `DiscoErrors.Solution]
  let required : List Name := [`DiscoErrorsChallenge.finalCover, `DiscoErrorsChallenge.noLossRooting, `DiscoErrorsChallenge.rawMargin, `DiscoErrorsChallenge.rawTail, `DiscoErrorsChallenge.smallLossMargin, `DiscoErrorsChallenge.internodeTransfer, `DiscoErrorsChallenge.normalizedTail, `DiscoErrorsChallenge.rawVariance, `DiscoErrorsChallenge.mark_budget, `DiscoErrorsChallenge.conditional_mark, `DiscoErrorsChallenge.mark_probability, `DiscoErrorsChallenge.internodeSharp, `DiscoErrorsChallenge.internodePopulation, `DiscoErrorsChallenge.internodeConcentration, `DiscoErrorsChallenge.iidContrasts, `DiscoErrorsChallenge.uniqueScore, `DiscoErrorsChallenge.cleanBias, `DiscoErrorsChallenge.concatTransfer, `DiscoErrorsChallenge.concatPinsker, `DiscoErrorsChallenge.concatSeparation]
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
