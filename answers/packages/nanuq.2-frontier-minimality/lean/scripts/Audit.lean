module
public meta import Lean.Elab.Command
import all SplitHexagon
import all SplitHexagon.Bouquet
import all SplitHexagon.Criteria
import all SplitHexagon.Dart
import all SplitHexagon.Defs
import all SplitHexagon.Descent
import all SplitHexagon.Geodesic
import all SplitHexagon.Main
import all SplitHexagon.Patches
import all SplitHexagon.Solution
import all SplitHexagon.Space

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
  [("lem:hex", ``SplitHexagon.outer_codes),
   ("lem:hex", ``SplitHexagon.base_edge_count),
   ("lem:hex", ``SplitHexagon.frontier_count),
   ("lem:hex", ``SplitHexagon.frontier_color_multiplicities),
   ("lem:hex", ``SplitHexagon.no_outer_chords),
   ("lem:hex", ``SplitHexagon.only_three_neighbor_centers),
   ("lem:hex", ``SplitHexagon.only_two_center_choices),
   ("lem:hex", ``SplitHexagon.color_separation),
   ("lem:hex", ``SplitHexagon.cut_partitions),
   ("lem:hex", ``SplitHexagon.nonempty_sides),
   ("lem:hex", ``SplitHexagon.four_color_intersections),
   ("lem:hex", ``SplitHexagon.separate_tilings),
   ("lem:hex", ``SplitHexagon.exact_rhombi),
   ("lem:hex", ``SplitHexagon.core_face_counts),
   ("lem:hex", ``SplitHexagon.planar_proper_crossings_absent),
   ("lem:hex", ``SplitHexagon.edge_minimal_witness),
   ("lem:octagon", ``SplitHexagon.five_core_edge_counts),
   ("lem:octagon", ``SplitHexagon.five_frontier_count),
   ("lem:octagon", ``SplitHexagon.five_color_multiplicities),
   ("lem:octagon", ``SplitHexagon.five_edge_color_sound),
   ("lem:octagon", ``SplitHexagon.five_all_color_cuts),
   ("lem:octagon", ``SplitHexagon.five_only_two_diagonals),
   ("lem:octagon", ``SplitHexagon.five_inserted_chords_sound),
   ("lem:octagon", ``SplitHexagon.five_exact_rhombi),
   ("lem:octagon", ``SplitHexagon.five_no_proper_crossings),
   ("lem:octagon", ``SplitHexagon.five_face_count),
   ("lem:octagon", ``SplitHexagon.five_strict_edge_separation),
   ("lem:local", ``SplitHexagon.greedy),
   ("lem:local", ``SplitHexagon.edge_cost),
   ("lem:octagon", ``SplitHexagon.five_failure),
   ("lem:local", ``SplitHexagon.node_codes),
   ("thm:glue", ``SplitHexagon.isometric),
   ("thm:count", ``SplitHexagon.distinguish),
   ("thm:count", ``SplitHexagon.sizes),
   ("thm:count", ``SplitHexagon.multiplicities),
   ("lem:criteria", ``SplitHexagon.frontier_test),
   ("lem:criteria", ``SplitHexagon.edge_test),
   ("lem:patch", ``SplitHexagon.patch_metric),
   ("lem:patch", ``SplitHexagon.patch_plane),
   ("lem:patch", ``SplitHexagon.patch_faces),
   ("lem:patch", ``SplitHexagon.patch_distinct),
   ("thm:strict", ``SplitHexagon.strict_metric)]

elab "#verify_splithexagon" : command => do
  let env ← getEnv
  let included : List Name := [`SplitHexagon, `SplitHexagon.Bouquet, `SplitHexagon.Criteria, `SplitHexagon.Dart, `SplitHexagon.Defs, `SplitHexagon.Descent, `SplitHexagon.Geodesic, `SplitHexagon.Main, `SplitHexagon.Patches, `SplitHexagon.Solution, `SplitHexagon.Space]
  let required : List Name := [`SplitHexagonChallenge.outer_codes, `SplitHexagonChallenge.base_edge_count, `SplitHexagonChallenge.frontier_count, `SplitHexagonChallenge.frontier_color_multiplicities, `SplitHexagonChallenge.no_outer_chords, `SplitHexagonChallenge.only_three_neighbor_centers, `SplitHexagonChallenge.only_two_center_choices, `SplitHexagonChallenge.color_separation, `SplitHexagonChallenge.cut_partitions, `SplitHexagonChallenge.nonempty_sides, `SplitHexagonChallenge.four_color_intersections, `SplitHexagonChallenge.separate_tilings, `SplitHexagonChallenge.exact_rhombi, `SplitHexagonChallenge.core_face_counts, `SplitHexagonChallenge.planar_proper_crossings_absent, `SplitHexagonChallenge.edge_minimal_witness, `SplitHexagonChallenge.five_core_edge_counts, `SplitHexagonChallenge.five_frontier_count, `SplitHexagonChallenge.five_color_multiplicities, `SplitHexagonChallenge.five_edge_color_sound, `SplitHexagonChallenge.five_all_color_cuts, `SplitHexagonChallenge.five_only_two_diagonals, `SplitHexagonChallenge.five_inserted_chords_sound, `SplitHexagonChallenge.five_exact_rhombi, `SplitHexagonChallenge.five_no_proper_crossings, `SplitHexagonChallenge.five_face_count, `SplitHexagonChallenge.five_strict_edge_separation, `SplitHexagonChallenge.greedy, `SplitHexagonChallenge.edge_cost, `SplitHexagonChallenge.five_failure, `SplitHexagonChallenge.node_codes, `SplitHexagonChallenge.isometric, `SplitHexagonChallenge.distinguish, `SplitHexagonChallenge.sizes, `SplitHexagonChallenge.multiplicities, `SplitHexagonChallenge.frontier_test, `SplitHexagonChallenge.edge_test, `SplitHexagonChallenge.patch_metric, `SplitHexagonChallenge.patch_plane, `SplitHexagonChallenge.patch_faces, `SplitHexagonChallenge.patch_distinct, `SplitHexagonChallenge.strict_metric]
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

#verify_splithexagon
