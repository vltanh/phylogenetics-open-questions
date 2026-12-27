module
public meta import Lean.Elab.Command
import all CoopVerify
import all CoopVerify.Basic
import all CoopVerify.Bridge
import all CoopVerify.Certificate
import all CoopVerify.Compression
import all CoopVerify.Core
import all CoopVerify.CoreDefs
import all CoopVerify.Defs
import all CoopVerify.Dual
import all CoopVerify.DualDefs
import all CoopVerify.Fan
import all CoopVerify.FanDefs
import all CoopVerify.Gate
import all CoopVerify.HubData
import all CoopVerify.HubDefs
import all CoopVerify.Hubs
import all CoopVerify.Ladder
import all CoopVerify.LadderDefs
import all CoopVerify.Main
import all CoopVerify.Optimal
import all CoopVerify.Profile
import all CoopVerify.ProfileDefs
import all CoopVerify.Reference
import all CoopVerify.Search
import all CoopVerify.SearchDefs
import all CoopVerify.Selection
import all CoopVerify.Solution
import all CoopVerify.SplitDefs
import all CoopVerify.Splits
import all CoopVerify.Statements
import all CoopVerify.Witness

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
  [("lem:core", ``CoopVerify.Proof.singleton_bound),
   ("lem:core", ``CoopVerify.Proof.kernel_size_bound),
   ("lem:bridge", ``CoopVerify.Proof.bridge_order),
   ("thm:fan", ``CoopVerify.Proof.repelling_paths_disjoint),
   ("thm:example", ``CoopVerify.Proof.three_face_upper),
   ("prop:selection", ``CoopVerify.Proof.no_low_face_selection),
   ("thm:fan", ``CoopVerify.Proof.fan_inequality),
   ("thm:example", ``CoopVerify.Proof.three_face_minimum),
   ("thm:example", ``CoopVerify.Proof.fixed_route_certificate),
   ("lem:weights", ``CoopVerify.Proof.singleton_identity),
   ("lem:weights", ``CoopVerify.Proof.circular_difference),
   ("lem:flow", ``CoopVerify.Proof.parity_cut_bound),
   ("thm:route", ``CoopVerify.Proof.reweight_by_support),
   ("thm:route", ``CoopVerify.Proof.integral_loads),
   ("lem:sum", ``CoopVerify.Proof.shared_geodesic_vertex),
   ("lem:sum", ``CoopVerify.Proof.rank_gluing),
   ("lem:prices", ``CoopVerify.Proof.bounded_core_prices),
   ("lem:runs", ``CoopVerify.Proof.route_collision),
   ("lem:runs", ``CoopVerify.Proof.aligned_ladders),
   ("lem:profiles", ``CoopVerify.Proof.event_limit),
   ("lem:profiles", ``CoopVerify.Proof.prefix_profile),
   ("lem:profiles", ``CoopVerify.Proof.panel_equivalence),
   ("thm:search", ``CoopVerify.Proof.compressed_search),
   ("lem:paint", ``CoopVerify.Proof.event_painting),
   ("lem:paint", ``CoopVerify.Proof.bounded_face_coloring),
   ("thm:hubs", ``CoopVerify.Proof.maximal_incident_cliques),
   ("lem:gate", ``CoopVerify.Proof.exclusive_chord),
   ("lem:gate", ``CoopVerify.Proof.sector_threshold),
   ("thm:hubs", ``CoopVerify.Proof.two_hub_extension),
   ("thm:example", ``CoopVerify.Proof.odd_cycle_obstruction),
   ("lem:copies", ``CoopVerify.Proof.ordered_copies),
   ("lem:fans", ``CoopVerify.Proof.ladder_shape),
   ("thm:compact", ``CoopVerify.Proof.compressed_size),
   ("lem:core", ``CoopVerify.pendant),
   ("lem:core", ``CoopVerify.kernel),
   ("lem:bridge", ``CoopVerify.sorted),
   ("thm:fan", ``CoopVerify.repelling),
   ("thm:fan", ``CoopVerify.fan_count),
   ("thm:fan", ``CoopVerify.incompatible),
   ("thm:example", ``CoopVerify.data_lower),
   ("thm:example", ``CoopVerify.connected_reference),
   ("thm:example", ``CoopVerify.fits_reference),
   ("thm:example", ``CoopVerify.upper_check),
   ("thm:example", ``CoopVerify.split_check),
   ("thm:example", ``CoopVerify.realizes_data),
   ("thm:example", ``CoopVerify.distance_certificate_sound),
   ("prop:selection", ``CoopVerify.obstruction),
   ("prop:selection", ``CoopVerify.checkTheta),
   ("prop:selection", ``CoopVerify.checkEight),
   ("prop:selection", ``CoopVerify.cycleCut),
   ("lem:weights", ``CoopVerify.isolates_formula),
   ("lem:weights", ``CoopVerify.chord_formula),
   ("lem:flow", ``CoopVerify.cut_charge),
   ("lem:flow", ``CoopVerify.split_separates),
   ("thm:route", ``CoopVerify.thin),
   ("thm:route", ``CoopVerify.Tight.evaluates),
   ("lem:sum", ``CoopVerify.overlap),
   ("lem:sum", ``CoopVerify.rank_union),
   ("lem:prices", ``CoopVerify.price_test),
   ("lem:prices", ``CoopVerify.choose_shortest),
   ("lem:runs", ``CoopVerify.Runs.convex),
   ("lem:runs", ``CoopVerify.Runs.mates),
   ("lem:runs", ``CoopVerify.Runs.image),
   ("lem:runs", ``CoopVerify.collision),
   ("lem:profiles", ``CoopVerify.transfer),
   ("lem:profiles", ``CoopVerify.profile_step),
   ("lem:profiles", ``CoopVerify.active_preserves),
   ("thm:search", ``CoopVerify.solve),
   ("thm:search", ``CoopVerify.equivalent),
   ("lem:paint", ``CoopVerify.paint_cover),
   ("lem:paint", ``CoopVerify.paint_of_routes),
   ("lem:gate", ``CoopVerify.corridor_order),
   ("lem:gate", ``CoopVerify.corridor_cut),
   ("lem:gate", ``CoopVerify.saturate),
   ("thm:hubs", ``CoopVerify.saturate_two),
   ("thm:hubs", ``CoopVerify.extension),
   ("thm:example", ``CoopVerify.triangle)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`CoopVerify, `CoopVerify.Basic, `CoopVerify.Bridge, `CoopVerify.Certificate, `CoopVerify.Compression, `CoopVerify.Core, `CoopVerify.CoreDefs, `CoopVerify.Defs, `CoopVerify.Dual, `CoopVerify.DualDefs, `CoopVerify.Fan, `CoopVerify.FanDefs, `CoopVerify.Gate, `CoopVerify.HubData, `CoopVerify.HubDefs, `CoopVerify.Hubs, `CoopVerify.Ladder, `CoopVerify.LadderDefs, `CoopVerify.Main, `CoopVerify.Optimal, `CoopVerify.Profile, `CoopVerify.ProfileDefs, `CoopVerify.Reference, `CoopVerify.Search, `CoopVerify.SearchDefs, `CoopVerify.Selection, `CoopVerify.Solution, `CoopVerify.SplitDefs, `CoopVerify.Splits, `CoopVerify.Statements, `CoopVerify.Witness]
  let required : List Name := [`CoopVerify.singleton_bound, `CoopVerify.kernel_size_bound, `CoopVerify.bridge_order, `CoopVerify.repelling_paths_disjoint, `CoopVerify.three_face_upper, `CoopVerify.no_low_face_selection, `CoopVerify.fan_inequality, `CoopVerify.three_face_minimum, `CoopVerify.fixed_route_certificate, `CoopVerify.singleton_identity, `CoopVerify.circular_difference, `CoopVerify.parity_cut_bound, `CoopVerify.reweight_by_support, `CoopVerify.integral_loads, `CoopVerify.shared_geodesic_vertex, `CoopVerify.rank_gluing, `CoopVerify.bounded_core_prices, `CoopVerify.route_collision, `CoopVerify.aligned_ladders, `CoopVerify.event_limit, `CoopVerify.prefix_profile, `CoopVerify.panel_equivalence, `CoopVerify.compressed_search, `CoopVerify.event_painting, `CoopVerify.bounded_face_coloring, `CoopVerify.maximal_incident_cliques, `CoopVerify.exclusive_chord, `CoopVerify.sector_threshold, `CoopVerify.two_hub_extension, `CoopVerify.odd_cycle_obstruction, `CoopVerify.ordered_copies, `CoopVerify.ladder_shape, `CoopVerify.compressed_size]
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
