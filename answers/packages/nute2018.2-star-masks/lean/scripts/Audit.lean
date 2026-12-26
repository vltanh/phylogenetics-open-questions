module
public meta import Lean.Elab.Command
import all MaskSTAR.Attain
import all MaskSTAR.Contrast
import all MaskSTAR.Correction
import all MaskSTAR.Cost
import all MaskSTAR.Coverage
import all MaskSTAR.Defs
import all MaskSTAR.Recovery
import all MaskSTAR.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`MaskSTAR.Attain, `MaskSTAR.Contrast, `MaskSTAR.Correction, `MaskSTAR.Cost, `MaskSTAR.Coverage, `MaskSTAR.Defs, `MaskSTAR.Recovery, `MaskSTAR.Solution]
  let required : List Name := [`MaskSTARChallenge.cancel, `MaskSTARChallenge.targetAlt, `MaskSTARChallenge.hidden, `MaskSTARChallenge.maskAlt, `MaskSTARChallenge.complete, `MaskSTARChallenge.positive, `MaskSTARChallenge.sumVisible, `MaskSTARChallenge.inversion, `MaskSTARChallenge.unbiased, `MaskSTARChallenge.fullIff, `MaskSTARChallenge.uniqueness, `MaskSTARChallenge.strictGrowth, `MaskSTARChallenge.onlyExtremes, `MaskSTARChallenge.missingWitness, `MaskSTARChallenge.nonflat, `MaskSTARChallenge.burden, `MaskSTARChallenge.budgetSharp, `MaskSTARChallenge.inject, `MaskSTARChallenge.fit, `MaskSTARChallenge.clade, `MaskSTARChallenge.sideGap, `MaskSTARChallenge.unrootedGap, `MaskSTARChallenge.mergeGap, `MaskSTARChallenge.weighted, `MaskSTARChallenge.threshold]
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
