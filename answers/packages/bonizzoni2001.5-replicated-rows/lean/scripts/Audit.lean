module
public meta import Lean.Elab.Command
import all GuideSP.Collision
import all GuideSP.Defs
import all GuideSP.Density
import all GuideSP.Frames
import all GuideSP.Frequency
import all GuideSP.Guarantee
import all GuideSP.Mean
import all GuideSP.Merge
import all GuideSP.Scripts
import all GuideSP.Spacing
import all GuideSP.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`GuideSP.Collision, `GuideSP.Defs, `GuideSP.Density, `GuideSP.Frames, `GuideSP.Frequency, `GuideSP.Guarantee, `GuideSP.Mean, `GuideSP.Merge, `GuideSP.Scripts, `GuideSP.Spacing, `GuideSP.Solution]
  let required : List Name := [`GuideSPChallenge.spokes, `GuideSPChallenge.blend, `GuideSPChallenge.frequency, `GuideSPChallenge.original, `GuideSPChallenge.collision, `GuideSPChallenge.profileColumn, `GuideSPChallenge.profile, `GuideSPChallenge.squareColumn, `GuideSPChallenge.occupied, `GuideSPChallenge.directions, `GuideSPChallenge.density, `GuideSPChallenge.productDist, `GuideSPChallenge.transfer, `GuideSPChallenge.slotSteps, `GuideSPChallenge.stability, `GuideSPChallenge.direct, `GuideSPChallenge.reliable, `GuideSPChallenge.ratio, `GuideSPChallenge.subTwo, `GuideSPChallenge.preserve, `GuideSPChallenge.pin, `GuideSPChallenge.separated]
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
