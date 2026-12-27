module
public meta import Lean.Elab.Command
import all SlowSites.Defs
import all SlowSites.Law
import all SlowSites.Packing
import all SlowSites.Selection
import all SlowSites.Signs
import all SlowSites.Tails
import all SlowSites.Transfer
import all SlowSites.Vote
import all SlowSites.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SlowSites.Defs, `SlowSites.Law, `SlowSites.Packing, `SlowSites.Selection, `SlowSites.Signs, `SlowSites.Tails, `SlowSites.Transfer, `SlowSites.Vote, `SlowSites.Solution]
  let required : List Name := [`SlowSitesChallenge.thinning, `SlowSitesChallenge.margin, `SlowSitesChallenge.classify, `SlowSitesChallenge.concentration, `SlowSitesChallenge.pilotBound, `SlowSitesChallenge.selectionBound, `SlowSitesChallenge.transfer, `SlowSitesChallenge.shortfall, `SlowSitesChallenge.amplify, `SlowSitesChallenge.lengthBound, `SlowSitesChallenge.binaryFactors, `SlowSitesChallenge.pathPanel]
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
