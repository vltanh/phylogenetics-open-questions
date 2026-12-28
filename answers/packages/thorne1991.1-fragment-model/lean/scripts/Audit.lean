module
public meta import Lean.Elab.Command
import all FragmentLaw.Binary
import all FragmentLaw.Cuts
import all FragmentLaw.Defs
import all FragmentLaw.Example
import all FragmentLaw.Inversion
import all FragmentLaw.Long
import all FragmentLaw.Masks
import all FragmentLaw.Paths
import all FragmentLaw.Recursion
import all FragmentLaw.Symmetry
import all FragmentLaw.TileDefs
import all FragmentLaw.Tiles
import all FragmentLaw.Truncation
import all FragmentLaw.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`FragmentLaw.Binary, `FragmentLaw.Cuts, `FragmentLaw.Defs, `FragmentLaw.Example, `FragmentLaw.Inversion, `FragmentLaw.Long, `FragmentLaw.Masks, `FragmentLaw.Paths, `FragmentLaw.Recursion, `FragmentLaw.Symmetry, `FragmentLaw.TileDefs, `FragmentLaw.Tiles, `FragmentLaw.Truncation, `FragmentLaw.Solution]
  let required : List Name := [`FragmentLawChallenge.climb, `FragmentLawChallenge.pathLaw, `FragmentLawChallenge.expand, `FragmentLawChallenge.forward, `FragmentLawChallenge.collapse, `FragmentLawChallenge.factor, `FragmentLawChallenge.positiveForm, `FragmentLawChallenge.solve, `FragmentLawChallenge.exchange, `FragmentLawChallenge.link, `FragmentLawChallenge.extend, `FragmentLawChallenge.parityBounds, `FragmentLawChallenge.odd, `FragmentLawChallenge.reflect, `FragmentLawChallenge.stochastic, `FragmentLawChallenge.semigroup, `FragmentLawChallenge.edgeFlux, `FragmentLawChallenge.reverseEnds, `FragmentLawChallenge.tileBalance, `FragmentLawChallenge.tileMass, `FragmentLawChallenge.mixture, `FragmentLawChallenge.segment, `FragmentLawChallenge.weights, `FragmentLawChallenge.partition, `FragmentLawChallenge.lengthLaw, `FragmentLawChallenge.single, `FragmentLawChallenge.flag, `FragmentLawChallenge.exactCost, `FragmentLawChallenge.total, `FragmentLawChallenge.truncate, `FragmentLawChallenge.spectrum, `FragmentLawChallenge.inverse, `FragmentLawChallenge.context]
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
