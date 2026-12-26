module
public meta import Lean.Elab.Command
import all LevelTwoMarkers
import all LevelTwoMarkers.Assemble
import all LevelTwoMarkers.Defs
import all LevelTwoMarkers.Lists
import all LevelTwoMarkers.MarkerDefs
import all LevelTwoMarkers.Noise
import all LevelTwoMarkers.NoiseDefs
import all LevelTwoMarkers.Panel
import all LevelTwoMarkers.PanelDefs
import all LevelTwoMarkers.Rank
import all LevelTwoMarkers.Reconstruct
import all LevelTwoMarkers.Route
import all LevelTwoMarkers.RouteDefs
import all LevelTwoMarkers.Seed
import all LevelTwoMarkers.Sort
import all LevelTwoMarkers.SortDefs
import all LevelTwoMarkers.Solution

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
  [("lem:projection", ``LevelTwoMarkers.projection_preserves_arc_concatenation),
   ("lem:survival", ``LevelTwoMarkers.sink_survives),
   ("lem:search", ``LevelTwoMarkers.seed_search),
   ("thm:sort", ``LevelTwoMarkers.pair_rank),
   ("thm:sort", ``LevelTwoMarkers.arc_identification),
   ("thm:sort", ``LevelTwoMarkers.replay_sort),
   ("thm:sort", ``LevelTwoMarkers.trinet_assembly),
   ("thm:main", ``LevelTwoMarkers.unseeded_assembly),
   ("thm:noise", ``LevelTwoMarkers.trace_failure),
   ("thm:noise", ``LevelTwoMarkers.vote_replacements),
   ("thm:noise", ``LevelTwoMarkers.robust_trace),
   ("lem:missing", ``LevelTwoMarkers.all_adjacent_comparisons_fix_permutation),
   ("lem:swap", ``LevelTwoMarkers.omitted_adjacent_swap_is_invisible),
   ("prop:nonadaptive", ``LevelTwoMarkers.query_cover_requires_pairs),
   ("prop:nonadaptive", ``LevelTwoMarkers.panel_iff),
   ("prop:nonadaptive", ``LevelTwoMarkers.panel_bound)]

elab "#verify_markers" : command => do
  let env ← getEnv
  let included : List Name := [`LevelTwoMarkers, `LevelTwoMarkers.Assemble, `LevelTwoMarkers.Defs, `LevelTwoMarkers.Lists, `LevelTwoMarkers.MarkerDefs, `LevelTwoMarkers.Noise, `LevelTwoMarkers.NoiseDefs, `LevelTwoMarkers.Panel, `LevelTwoMarkers.PanelDefs, `LevelTwoMarkers.Rank, `LevelTwoMarkers.Reconstruct, `LevelTwoMarkers.Route, `LevelTwoMarkers.RouteDefs, `LevelTwoMarkers.Seed, `LevelTwoMarkers.Sort, `LevelTwoMarkers.SortDefs, `LevelTwoMarkers.Solution]
  let required : List Name := [`LevelTwoMarkersChallenge.projection_preserves_arc_concatenation, `LevelTwoMarkersChallenge.omitted_adjacent_swap_is_invisible, `LevelTwoMarkersChallenge.all_adjacent_comparisons_fix_permutation, `LevelTwoMarkersChallenge.query_cover_requires_pairs, `LevelTwoMarkersChallenge.sink_survives, `LevelTwoMarkersChallenge.seed_search, `LevelTwoMarkersChallenge.pair_rank, `LevelTwoMarkersChallenge.arc_identification, `LevelTwoMarkersChallenge.replay_sort, `LevelTwoMarkersChallenge.trinet_assembly, `LevelTwoMarkersChallenge.unseeded_assembly, `LevelTwoMarkersChallenge.trace_failure, `LevelTwoMarkersChallenge.panel_iff, `LevelTwoMarkersChallenge.panel_bound, `LevelTwoMarkersChallenge.vote_replacements, `LevelTwoMarkersChallenge.robust_trace]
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

#verify_markers
