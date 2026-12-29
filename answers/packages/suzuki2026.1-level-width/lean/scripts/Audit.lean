module
public meta import Lean.Elab.Command
import all LevelWidth
import all LevelWidth.Certificates
import all LevelWidth.Defs
import all LevelWidth.Main
import all LevelWidth.PackingDefs
import all LevelWidth.ProfileDefs
import all LevelWidth.Profiles
import all LevelWidth.Solution
import all LevelWidth.Threads
import all LevelWidth.Width
import all LevelWidth.WidthDefs
import all LevelWidth.Witness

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
  [("thm:xp", ``LevelWidthProof.cap_join),
   ("thm:xp", ``LevelWidthProof.cap_choice),
   ("thm:approx", ``LevelWidthProof.rounded_join_bound),
   ("thm:ladder", ``LevelWidthProof.gadget_forces_route),
   ("lem:witness", ``LevelWidthProof.common_block),
   ("thm:xp", ``LevelWidthProof.cap_exact),
   ("thm:approx", ``LevelWidthProof.rounded_term),
   ("thm:approx", ``LevelWidthProof.scale_bound),
   ("thm:approx", ``LevelWidthProof.selected_bound),
   ("thm:packing", ``LevelWidthProof.cycle_solid),
   ("thm:packing", ``LevelWidthProof.route_load),
   ("thm:packing", ``LevelWidthProof.lift_level),
   ("thm:packing", ``LevelWidthProof.packing_threshold),
   ("thm:packing", ``LevelWidthProof.cutwidth_trace),
   ("thm:xp", ``LevelWidthProof.root_threshold),
   ("thm:packing", ``LevelWidthProof.forced_stage)]

elab "#verify_levelwidth" : command => do
  let env ← getEnv
  let included : List Name := [`LevelWidth, `LevelWidth.Certificates, `LevelWidth.Defs, `LevelWidth.Main, `LevelWidth.PackingDefs, `LevelWidth.ProfileDefs, `LevelWidth.Profiles, `LevelWidth.Solution, `LevelWidth.Threads, `LevelWidth.Width, `LevelWidth.WidthDefs, `LevelWidth.Witness]
  let required : List Name := [`LevelWidthChallenge.cap_join, `LevelWidthChallenge.cap_choice, `LevelWidthChallenge.rounded_join_bound, `LevelWidthChallenge.gadget_forces_route, `LevelWidthChallenge.common_block, `LevelWidthChallenge.cap_exact, `LevelWidthChallenge.rounded_term, `LevelWidthChallenge.scale_bound, `LevelWidthChallenge.selected_bound, `LevelWidthChallenge.cycle_solid, `LevelWidthChallenge.route_load, `LevelWidthChallenge.lift_level, `LevelWidthChallenge.packing_threshold, `LevelWidthChallenge.cutwidth_trace, `LevelWidthChallenge.root_threshold, `LevelWidthChallenge.forced_stage]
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

#verify_levelwidth
