module
public meta import Lean.Elab.Command
import all QuartetPack.Defs
import all QuartetPack.Packing
import all QuartetPack.Ranks
import all QuartetPack.Scoring
import all QuartetPack.Trees
import all QuartetPack.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetPack.Defs, `QuartetPack.Packing, `QuartetPack.Ranks, `QuartetPack.Scoring, `QuartetPack.Trees, `QuartetPack.Solution]
  let required : List Name := [`QuartetPackChallenge.encode, `QuartetPackChallenge.extend, `QuartetPackChallenge.internal, `QuartetPackChallenge.nested, `QuartetPackChallenge.readback, `QuartetPackChallenge.decode, `QuartetPackChallenge.sideTest, `QuartetPackChallenge.quartet, `QuartetPackChallenge.anchorNested, `QuartetPackChallenge.anchorRead, `QuartetPackChallenge.leafRead, `QuartetPackChallenge.farther, `QuartetPackChallenge.rankTable, `QuartetPackChallenge.rankTest, `QuartetPackChallenge.countRank, `QuartetPackChallenge.exclude, `QuartetPackChallenge.saturate, `QuartetPackChallenge.conflict, `QuartetPackChallenge.unitShift, `QuartetPackChallenge.packed, `QuartetPackChallenge.optimum, `QuartetPackChallenge.certificate, `QuartetPackChallenge.native, `QuartetPackChallenge.incident, `QuartetPackChallenge.extendSeen, `QuartetPackChallenge.joinSeen, `QuartetPackChallenge.earlier, `QuartetPackChallenge.sumBit, `QuartetPackChallenge.scoring]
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
