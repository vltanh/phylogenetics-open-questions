module

public meta import Lean.Elab.Command
import all IncompleteDistance.Anchor
import all IncompleteDistance.AnchorSharp
import all IncompleteDistance.Comb
import all IncompleteDistance.Competitor
import all IncompleteDistance.Extend
import all IncompleteDistance.Frame
import all IncompleteDistance.Graft
import all IncompleteDistance.GraftMetric
import all IncompleteDistance.Hierarchy
import all IncompleteDistance.Main
import all IncompleteDistance.Model
import all IncompleteDistance.Quartet
import all IncompleteDistance.Root
import all IncompleteDistance.Separation
import all IncompleteDistance.Weights
import all IncompleteDistance.Solution

/-! Kernel axiom audit. -/
open Lean Elab Command

elab "audit_incomplete_distance" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`IncompleteDistanceChallenge.universalMask, `IncompleteDistanceChallenge.matchingQuartet, `IncompleteDistanceChallenge.matchingSharp, `IncompleteDistanceChallenge.completeSharp, `IncompleteDistanceChallenge.anchorComponents, `IncompleteDistanceChallenge.anchorHeight, `IncompleteDistanceChallenge.anchorSharp, `IncompleteDistanceChallenge.anchorExactWeights, `IncompleteDistanceChallenge.matchingUnique, `IncompleteDistanceChallenge.anchorCompetitor, `IncompleteDistanceChallenge.competitorSharp, `IncompleteDistanceChallenge.anchorCertificate, `IncompleteDistanceChallenge.certificateSharp]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`IncompleteDistance).isPrefixOf m && m != `IncompleteDistance.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_incomplete_distance
