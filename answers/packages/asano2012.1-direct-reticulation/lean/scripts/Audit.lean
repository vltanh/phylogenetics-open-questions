module
public meta import Lean.Elab.Command
import all DirectRF
import all DirectRF.Compare
import all DirectRF.Defs
import all DirectRF.Distance
import all DirectRF.Forest
import all DirectRF.Joint
import all DirectRF.JointDefs
import all DirectRF.Mark
import all DirectRF.OVDefs
import all DirectRF.Reduction
import all DirectRF.Solution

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
  [("shape", ``DirectRF.entry),
   ("shape", ``DirectRF.inside),
   ("cert", ``DirectRF.propagate),
   ("cert", ``DirectRF.certificate),
   ("marks", ``DirectRF.marks),
   ("marks", ``DirectRF.marked),
   ("marks", ``DirectRF.discard),
   ("keys", ``DirectRF.unique),
   ("keys", ``DirectRF.away),
   ("keys", ``DirectRF.expand),
   ("keys", ``DirectRF.interval),
   ("keys", ``DirectRF.compare),
   ("agg", ``DirectRF.multiplicity),
   ("agg", ``DirectRF.total_overlap),
   ("agg", ``DirectRF.distance),
   ("refine", ``DirectRF.refine),
   ("trip", ``DirectRF.paired_key),
   ("trip", ``DirectRF.eligibility),
   ("trip", ``DirectRF.strict_pair),
   ("ov", ``DirectRF.orthogonal),
   ("ov", ``DirectRF.test_path),
   ("ov", ``DirectRF.test_orthogonal)]

elab "#verify_directrf" : command => do
  let env ← getEnv
  let included : List Name := [`DirectRF, `DirectRF.Compare, `DirectRF.Defs, `DirectRF.Distance, `DirectRF.Forest, `DirectRF.Joint, `DirectRF.JointDefs, `DirectRF.Mark, `DirectRF.OVDefs, `DirectRF.Reduction, `DirectRF.Solution]
  let required : List Name := [`DirectRFChallenge.entry, `DirectRFChallenge.inside, `DirectRFChallenge.propagate, `DirectRFChallenge.certificate, `DirectRFChallenge.marks, `DirectRFChallenge.marked, `DirectRFChallenge.discard, `DirectRFChallenge.unique, `DirectRFChallenge.away, `DirectRFChallenge.expand, `DirectRFChallenge.interval, `DirectRFChallenge.compare, `DirectRFChallenge.multiplicity, `DirectRFChallenge.total_overlap, `DirectRFChallenge.distance, `DirectRFChallenge.refine, `DirectRFChallenge.paired_key, `DirectRFChallenge.eligibility, `DirectRFChallenge.strict_pair, `DirectRFChallenge.orthogonal, `DirectRFChallenge.test_path, `DirectRFChallenge.test_orthogonal]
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

#verify_directrf
