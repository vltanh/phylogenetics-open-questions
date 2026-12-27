module
public meta import Lean.Elab.Command
import all CherryCuts.Bounds
import all CherryCuts.Defs
import all CherryCuts.Fork
import all CherryCuts.Marker
import all CherryCuts.Overlap
import all CherryCuts.Paths
import all CherryCuts.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CherryCuts.Bounds, `CherryCuts.Defs, `CherryCuts.Fork, `CherryCuts.Marker, `CherryCuts.Overlap, `CherryCuts.Paths, `CherryCuts.Solution]
  let required : List Name := [`CherryCutsChallenge.pendant, `CherryCutsChallenge.heavy, `CherryCutsChallenge.detached, `CherryCutsChallenge.paid, `CherryCutsChallenge.glue, `CherryCutsChallenge.paired, `CherryCutsChallenge.shared, `CherryCutsChallenge.coreBound, `CherryCutsChallenge.overhead, `CherryCutsChallenge.base, `CherryCutsChallenge.overlapRate, `CherryCutsChallenge.pathRate, `CherryCutsChallenge.longRate, `CherryCutsChallenge.journal, `CherryCutsChallenge.exchange, `CherryCutsChallenge.forceCut, `CherryCutsChallenge.distant, `CherryCutsChallenge.noCherry, `CherryCutsChallenge.multiple, `CherryCutsChallenge.budget]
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
