module
public meta import Lean.Elab.Command
import all LocalCompletions
import all LocalCompletions.Blocks
import all LocalCompletions.Count
import all LocalCompletions.Decode
import all LocalCompletions.Defs
import all LocalCompletions.Encode
import all LocalCompletions.Hub
import all LocalCompletions.Link
import all LocalCompletions.Main
import all LocalCompletions.Pairs
import all LocalCompletions.Pull
import all LocalCompletions.Retractions
import all LocalCompletions.Search
import all LocalCompletions.Solution
import all LocalCompletions.StarDefs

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
  [("match", ``LocalCompletions.matching_characterizes_possible_conflict),
   ("blocks", ``LocalCompletions.feasible_by_blocks),
   ("blocks", ``LocalCompletions.optimum_by_blocks),
   ("rows", ``LocalCompletions.feasible_by_row_core),
   ("rows", ``LocalCompletions.optimum_by_row_core),
   ("sites", ``LocalCompletions.feasible_by_site_runs),
   ("sites", ``LocalCompletions.optimum_by_site_runs),
   ("projection", ``LocalCompletions.projection_bound),
   ("sites", ``LocalCompletions.dominated_runs),
   ("search", ``LocalCompletions.fill_unique),
   ("search", ``LocalCompletions.search_size),
   ("search", ``LocalCompletions.best_fill),
   ("ranking", ``LocalCompletions.ranking),
   ("build", ``LocalCompletions.star_fills),
   ("build", ``LocalCompletions.star_good),
   ("hard", ``LocalCompletions.star_equivalence),
   ("hub", ``LocalCompletions.forced_cost)]

elab "#verify_localcompletions" : command => do
  let env ← getEnv
  let included : List Name := [`LocalCompletions, `LocalCompletions.Blocks, `LocalCompletions.Count, `LocalCompletions.Decode, `LocalCompletions.Defs, `LocalCompletions.Encode, `LocalCompletions.Hub, `LocalCompletions.Link, `LocalCompletions.Main, `LocalCompletions.Pairs, `LocalCompletions.Pull, `LocalCompletions.Retractions, `LocalCompletions.Search, `LocalCompletions.Solution, `LocalCompletions.StarDefs]
  let required : List Name := [`LocalCompletionsChallenge.matching_characterizes_possible_conflict, `LocalCompletionsChallenge.feasible_by_blocks, `LocalCompletionsChallenge.optimum_by_blocks, `LocalCompletionsChallenge.feasible_by_row_core, `LocalCompletionsChallenge.optimum_by_row_core, `LocalCompletionsChallenge.feasible_by_site_runs, `LocalCompletionsChallenge.optimum_by_site_runs, `LocalCompletionsChallenge.projection_bound, `LocalCompletionsChallenge.dominated_runs, `LocalCompletionsChallenge.fill_unique, `LocalCompletionsChallenge.search_size, `LocalCompletionsChallenge.best_fill, `LocalCompletionsChallenge.ranking, `LocalCompletionsChallenge.star_fills, `LocalCompletionsChallenge.star_good, `LocalCompletionsChallenge.star_equivalence, `LocalCompletionsChallenge.forced_cost]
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

#verify_localcompletions
