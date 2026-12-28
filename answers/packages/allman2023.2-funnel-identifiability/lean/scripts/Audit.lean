module
public meta import Lean.Elab.Command
import all FunnelLaws
import all FunnelLaws.Defs
import all FunnelLaws.Main
import all FunnelLaws.Solution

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
  [("lem:reduce", ``FunnelLaws.arm_formula),
   ("lem:compress", ``FunnelLaws.collapse_arm),
   ("thm:law", ``FunnelLaws.same_law),
   ("thm:law", ``FunnelLaws.compress_law),
   ("thm:inverse", ``FunnelLaws.quartet_inverse),
   ("lem:push", ``FunnelLaws.push_margins),
   ("lem:push", ``FunnelLaws.quartet_table),
   ("thm:full", ``FunnelLaws.full_iff),
   ("thm:levels", ``FunnelLaws.all_levels),
   ("thm:levels", ``FunnelLaws.average_success),
   ("lem:ramp", ``FunnelLaws.ramp_formula),
   ("thm:times", ``FunnelLaws.ramp_second),
   ("thm:times", ``FunnelLaws.times_recover),
   ("thm:times", ``FunnelLaws.times_stability)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`FunnelLaws, `FunnelLaws.Defs, `FunnelLaws.Main, `FunnelLaws.Solution]
  let required : List Name := [`FunnelLawsChallenge.arm_formula, `FunnelLawsChallenge.collapse_arm, `FunnelLawsChallenge.same_law, `FunnelLawsChallenge.compress_law, `FunnelLawsChallenge.quartet_inverse, `FunnelLawsChallenge.push_margins, `FunnelLawsChallenge.quartet_table, `FunnelLawsChallenge.full_iff, `FunnelLawsChallenge.all_levels, `FunnelLawsChallenge.average_success, `FunnelLawsChallenge.ramp_formula, `FunnelLawsChallenge.ramp_second, `FunnelLawsChallenge.times_recover, `FunnelLawsChallenge.times_stability]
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

#audit_covered
