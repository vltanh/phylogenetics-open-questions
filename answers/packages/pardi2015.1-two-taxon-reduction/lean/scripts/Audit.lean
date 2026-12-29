import Lean.Elab.Command
import NelpPairs.Branches
import NelpPairs.Collision
import NelpPairs.Compress
import NelpPairs.Cut
import NelpPairs.CutTree
import NelpPairs.Defs
import NelpPairs.Depth
import NelpPairs.Disjoint
import NelpPairs.Expand
import NelpPairs.Extend
import NelpPairs.Forks
import NelpPairs.IntegerBound
import NelpPairs.IntegerOrder
import NelpPairs.IntegerPath
import NelpPairs.IntegerTransport
import NelpPairs.IntegerVertex
import NelpPairs.Iso
import NelpPairs.Maximal
import NelpPairs.Observe
import NelpPairs.Paths
import NelpPairs.Pruned
import NelpPairs.Rectangle
import NelpPairs.Reduce
import NelpPairs.Results
import NelpPairs.Rigidity
import NelpPairs.TwoLeaf
import NelpPairs.Atlas
import NelpPairs.Construction
import NelpPairs.Counterexample
import NelpPairs.Instances
import NelpPairs.Spectrum
import NelpPairs.Solution

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("lem:rows", ``NelpPairs.Mixed.leftCodes),
   ("lem:rows", ``NelpPairs.Mixed.rightCodes),
   ("lem:rows", ``NelpPairs.display_rows),
   ("thm:failure", ``NelpPairs.mixed_pair),
   ("cor:small", ``NelpPairs.small_counterexample),
   ("lem:witness", ``NelpPairs.branch_retained),
   ("thm:detect", ``NelpPairs.Trace.survives),
   ("thm:detect", ``NelpPairs.nelp_detected_by_pairs),
   ("cor:two", ``NelpPairs.mixed_reduces_to_two),
   ("thm:rectangle", ``NelpPairs.rectangular_rigidity),
   ("thm:rectangle", ``NelpPairs.simultaneous_maxima),
   ("cor:trees", ``NelpPairs.tree_side_distinguishes),
   ("thm:integer", ``NelpPairs.Arith.integer_reweight),
   ("thm:integer", ``NelpPairs.integer_witness)]

elab "#verify_nelppairs" : command => do
  let env ← getEnv
  let included : List Name := [`NelpPairs.Branches, `NelpPairs.Collision, `NelpPairs.Compress, `NelpPairs.Cut, `NelpPairs.CutTree, `NelpPairs.Defs, `NelpPairs.Depth, `NelpPairs.Disjoint, `NelpPairs.Expand, `NelpPairs.Extend, `NelpPairs.Forks, `NelpPairs.IntegerBound, `NelpPairs.IntegerOrder, `NelpPairs.IntegerPath, `NelpPairs.IntegerTransport, `NelpPairs.IntegerVertex, `NelpPairs.Iso, `NelpPairs.Maximal, `NelpPairs.Observe, `NelpPairs.Paths, `NelpPairs.Pruned, `NelpPairs.Rectangle, `NelpPairs.Reduce, `NelpPairs.Results, `NelpPairs.Rigidity, `NelpPairs.TwoLeaf, `NelpPairs.Atlas, `NelpPairs.Construction, `NelpPairs.Counterexample, `NelpPairs.Instances, `NelpPairs.Spectrum, `NelpPairs.Solution]
  let required : List Name := [`NelpPairsChallenge.branch_retained, `NelpPairsChallenge.restriction_observation, `NelpPairsChallenge.nelp_detected_by_pairs, `NelpPairsChallenge.mixed_reduces_to_two, `NelpPairsChallenge.rectangular_rigidity, `NelpPairsChallenge.tree_side_distinguishes, `NelpPairsChallenge.integer_witness, `NelpPairsChallenge.simultaneous_maxima, `NelpPairsChallenge.integer_reweight, `NelpPairsChallenge.survives, `NelpPairsChallenge.display_rows, `NelpPairsChallenge.mixed_pair, `NelpPairsChallenge.small_counterexample]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_nelppairs
