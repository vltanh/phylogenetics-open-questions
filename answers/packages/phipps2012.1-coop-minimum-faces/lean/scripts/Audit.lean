module
public meta import Lean.Elab.Command
import all CoopMinimumFaces
import all CoopMinimumFaces.Area
import all CoopMinimumFaces.AreaCycle
import all CoopMinimumFaces.AreaDefs
import all CoopMinimumFaces.AreaMonotone
import all CoopMinimumFaces.AreaRatio
import all CoopMinimumFaces.Atlas
import all CoopMinimumFaces.Boundary
import all CoopMinimumFaces.Capacity
import all CoopMinimumFaces.Coding
import all CoopMinimumFaces.CombinatorialMap
import all CoopMinimumFaces.Corner
import all CoopMinimumFaces.CornerOrder
import all CoopMinimumFaces.CutCoding
import all CoopMinimumFaces.Cycle
import all CoopMinimumFaces.Decode
import all CoopMinimumFaces.Defs
import all CoopMinimumFaces.DiskDual
import all CoopMinimumFaces.Distance
import all CoopMinimumFaces.Edges
import all CoopMinimumFaces.Encode
import all CoopMinimumFaces.ExtractPath
import all CoopMinimumFaces.Face
import all CoopMinimumFaces.Geodesic
import all CoopMinimumFaces.GradientSpace
import all CoopMinimumFaces.Graft
import all CoopMinimumFaces.Interval
import all CoopMinimumFaces.Journey
import all CoopMinimumFaces.Leaves
import all CoopMinimumFaces.Main
import all CoopMinimumFaces.Minimum
import all CoopMinimumFaces.Mirror
import all CoopMinimumFaces.Opposite
import all CoopMinimumFaces.Orbits
import all CoopMinimumFaces.Packing
import all CoopMinimumFaces.Painting
import all CoopMinimumFaces.Parity
import all CoopMinimumFaces.Potential
import all CoopMinimumFaces.Profiles
import all CoopMinimumFaces.Reuse
import all CoopMinimumFaces.Roads
import all CoopMinimumFaces.Routes
import all CoopMinimumFaces.SearchDefs
import all CoopMinimumFaces.Shelling
import all CoopMinimumFaces.Sides
import all CoopMinimumFaces.Solution
import all CoopMinimumFaces.Splice
import all CoopMinimumFaces.SplitMap
import all CoopMinimumFaces.Suppress
import all CoopMinimumFaces.Surgery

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
  [("lem:degree", ``CoopMinimumFaces.Proof.normalized_size_bounds),
   ("thm:size", ``CoopMinimumFaces.Proof.compressed_network),
   ("thm:cert", ``CoopMinimumFaces.Proof.distance_certificate),
   ("thm:dual", ``CoopMinimumFaces.Proof.cut_from_network),
   ("thm:dual", ``CoopMinimumFaces.Proof.network_from_cut),
   ("thm:size", ``CoopMinimumFaces.Proof.small_realization),
   ("thm:cert", ``CoopMinimumFaces.Proof.certificate_exact),
   ("lem:nesting", ``CoopMinimumFaces.Proof.cheapest_sides_are_nested),
   ("thm:dual", ``CoopMinimumFaces.Proof.bounded_faces_iff_bounded_hidden),
   ("cor:edge", ``CoopMinimumFaces.Proof.faces_lower_from_edges),
   ("lem:expose", ``CoopMinimumFaces.Proof.peeling_preserves_distances),
   ("lem:bands", ``CoopMinimumFaces.Proof.peeling_preserves_bands),
   ("thm:shell", ``CoopMinimumFaces.Proof.shelling_routes),
   ("lem:load", ``CoopMinimumFaces.Proof.paths_give_capacity),
   ("thm:filling", ``CoopMinimumFaces.Proof.network_from_shelling),
   ("lem:area", ``CoopMinimumFaces.Proof.flat_edge_bound),
   ("lem:area", ``CoopMinimumFaces.Proof.geodesic_sides),
   ("lem:area", ``CoopMinimumFaces.Proof.disk_area_with_boundary),
   ("lem:area", ``CoopMinimumFaces.Proof.disk_area),
   ("lem:increase", ``CoopMinimumFaces.Proof.area_difference),
   ("lem:increase", ``CoopMinimumFaces.Proof.area_monotone),
   ("lem:increase", ``CoopMinimumFaces.Proof.area_comparison),
   ("thm:support", ``CoopMinimumFaces.Proof.support_lower_bound),
   ("thm:circle", ``CoopMinimumFaces.Proof.cycle_formula),
   ("thm:circle", ``CoopMinimumFaces.Proof.isometric_disk_bound),
   ("thm:loss", ``CoopMinimumFaces.Proof.contracting_disk_bound),
   ("thm:loss", ``CoopMinimumFaces.Proof.annular_transfer),
   ("lem:profiles", ``CoopMinimumFaces.Proof.outside_profile_bound),
   ("lem:profiles", ``CoopMinimumFaces.Proof.outside_transfer),
   ("lem:profiles", ``CoopMinimumFaces.Proof.internal_transfer),
   ("lem:across", ``CoopMinimumFaces.Proof.cross_test),
   ("lem:degree", ``CoopMinimumFaces.degree_bounds),
   ("lem:degree", ``CoopMinimumFaces.degree_identity),
   ("thm:cert", ``CoopMinimumFaces.potentials_characterize),
   ("thm:cert", ``CoopMinimumFaces.potential_exists),
   ("thm:cert", ``CoopMinimumFaces.potential_bound),
   ("thm:cert", ``CoopMinimumFaces.distance_exists),
   ("lem:nesting", ``CoopMinimumFaces.minimal_nested),
   ("lem:nesting", ``CoopMinimumFaces.minimal_exists),
   ("lem:nesting", ``CoopMinimumFaces.uncross),
   ("lem:nesting", ``CoopMinimumFaces.submodular_cut),
   ("lem:representation", ``CoopMinimumFaces.Coding.unwrap),
   ("lem:representation", ``CoopMinimumFaces.Coding.model_iff),
   ("lem:representation", ``CoopMinimumFaces.Coding.wrap),
   ("lem:representation", ``CoopMinimumFaces.encode),
   ("lem:representation", ``CoopMinimumFaces.decode),
   ("lem:representation", ``CoopMinimumFaces.Coding.num_faces),
   ("lem:representation", ``CoopMinimumFaces.Coding.read_tips),
   ("lem:representation", ``CoopMinimumFaces.Coding.rank_eq),
   ("lem:representation", ``CoopMinimumFaces.Coding.num_vertices),
   ("lem:normal", ``CoopMinimumFaces.Basis.minimize),
   ("lem:normal", ``CoopMinimumFaces.Minimal.compile),
   ("lem:normal", ``CoopMinimumFaces.Minimal.degree),
   ("lem:normal", ``CoopMinimumFaces.Minimal.plain),
   ("lem:normal", ``CoopMinimumFaces.Minimal.needed),
   ("lem:normal", ``CoopMinimumFaces.Minimal.no_corner),
   ("lem:normal", ``CoopMinimumFaces.Corner.down),
   ("lem:normal", ``CoopMinimumFaces.Corner.up),
   ("lem:normal", ``CoopMinimumFaces.models.transfer),
   ("lem:reuse", ``CoopMinimumFaces.Basis.routes),
   ("lem:reuse", ``CoopMinimumFaces.Minimal.edges),
   ("lem:reuse", ``CoopMinimumFaces.reached.complete),
   ("lem:reuse", ``CoopMinimumFaces.reuse.cost),
   ("thm:size", ``CoopMinimumFaces.thin_realization),
   ("lem:splice", ``CoopMinimumFaces.Layout.opposite),
   ("lem:splice", ``CoopMinimumFaces.Layout.inverse_opposite),
   ("lem:splice", ``CoopMinimumFaces.Layout.reverse_layout),
   ("lem:splice", ``CoopMinimumFaces.ReverseLayout.reflect),
   ("lem:splice", ``CoopMinimumFaces.splice_count),
   ("lem:gradient", ``CoopMinimumFaces.Opposed.gradient_complete),
   ("lem:gradient", ``CoopMinimumFaces.Opposed.telescoping),
   ("lem:gradient", ``CoopMinimumFaces.Opposed.hidden_flux),
   ("lem:gradient", ``CoopMinimumFaces.Opposed.terminal_flux),
   ("lem:interval", ``CoopMinimumFaces.Opposed.metric_cut),
   ("lem:interval", ``CoopMinimumFaces.Opposed.forward),
   ("lem:interval", ``CoopMinimumFaces.Opposed.inverse),
   ("lem:interval", ``CoopMinimumFaces.Opposed.band_for_odd),
   ("lem:interval", ``CoopMinimumFaces.oddPair.extract),
   ("lem:interval", ``CoopMinimumFaces.Coding.cut_iff),
   ("lem:leaves", ``CoopMinimumFaces.add_tips),
   ("lem:leaves", ``CoopMinimumFaces.Slot.layout),
   ("lem:leaves", ``CoopMinimumFaces.Slot.project),
   ("lem:leaves", ``CoopMinimumFaces.Slot.extend),
   ("lem:leaves", ``CoopMinimumFaces.Slot.rank),
   ("thm:dual", ``CoopMinimumFaces.to_cut_model),
   ("thm:dual", ``CoopMinimumFaces.of_cut_model),
   ("lem:expose", ``CoopMinimumFaces.Filling.Pack.swap),
   ("lem:expose", ``CoopMinimumFaces.Filling.Cap.transfer),
   ("lem:expose", ``CoopMinimumFaces.Filling.Cap.transfer'),
   ("lem:expose", ``CoopMinimumFaces.Filling.Cap.safe_exposed),
   ("lem:expose", ``CoopMinimumFaces.Filling.Cap.spare),
   ("lem:expose", ``CoopMinimumFaces.Filling.Cap.top),
   ("lem:expose", ``CoopMinimumFaces.Filling.Cap.overlap),
   ("lem:expose", ``CoopMinimumFaces.Filling.Cap.exposed),
   ("lem:bands", ``CoopMinimumFaces.Filling.direct),
   ("lem:bands", ``CoopMinimumFaces.Filling.separate),
   ("lem:bands", ``CoopMinimumFaces.Filling.Cap.two_bands),
   ("thm:shell", ``CoopMinimumFaces.Filling.Cap.bound_exposed),
   ("thm:shell", ``CoopMinimumFaces.Filling.Cap.collapse),
   ("thm:shell", ``CoopMinimumFaces.Filling.joined_use),
   ("thm:shell", ``CoopMinimumFaces.Filling.joined_cost),
   ("thm:shell", ``CoopMinimumFaces.Filling.Safe.no_cross),
   ("thm:shell", ``CoopMinimumFaces.Filling.Safe.first),
   ("thm:shell", ``CoopMinimumFaces.Filling.Safe.second),
   ("thm:shell", ``CoopMinimumFaces.Filling.Plan.routes),
   ("thm:shell", ``CoopMinimumFaces.Filling.Tight.combine),
   ("thm:shell", ``CoopMinimumFaces.Filling.Tight.single),
   ("thm:shell", ``CoopMinimumFaces.Filling.Tight.restore),
   ("thm:shell", ``CoopMinimumFaces.Filling.changes_xor),
   ("thm:shell", ``CoopMinimumFaces.Filling.Uses.cost),
   ("lem:load", ``CoopMinimumFaces.Filling.Tight.install),
   ("lem:load", ``CoopMinimumFaces.Filling.loaded_cost),
   ("lem:load", ``CoopMinimumFaces.Filling.weighted),
   ("lem:load", ``CoopMinimumFaces.Filling.Uses.toll),
   ("lem:load", ``CoopMinimumFaces.Filling.contribution),
   ("lem:load", ``CoopMinimumFaces.Filling.congr_cuts),
   ("lem:load", ``CoopMinimumFaces.Filling.index_mark),
   ("thm:filling", ``CoopMinimumFaces.Filling.allowed.well),
   ("lem:area", ``CoopMinimumFaces.Area.lattice),
   ("lem:area", ``CoopMinimumFaces.Area.side_changes),
   ("lem:area", ``CoopMinimumFaces.Area.integral),
   ("lem:area", ``CoopMinimumFaces.Area.estimate),
   ("lem:increase", ``CoopMinimumFaces.Area.polarization),
   ("lem:increase", ``CoopMinimumFaces.Area.monotone),
   ("lem:increase", ``CoopMinimumFaces.Area.ratio),
   ("thm:support", ``CoopMinimumFaces.Area.support_bound),
   ("thm:circle", ``CoopMinimumFaces.Area.cycle_area),
   ("thm:circle", ``CoopMinimumFaces.Area.interior_bound),
   ("thm:loss", ``CoopMinimumFaces.Area.density),
   ("thm:loss", ``CoopMinimumFaces.Area.collar),
   ("lem:profiles", ``CoopMinimumFaces.Filling.Monge.profile),
   ("lem:profiles", ``CoopMinimumFaces.Filling.Monge.classes),
   ("lem:profiles", ``CoopMinimumFaces.Filling.Monge.transport),
   ("lem:profiles", ``CoopMinimumFaces.Filling.DoubleEnvelope.ordered),
   ("lem:profiles", ``CoopMinimumFaces.Filling.DoubleEnvelope.nested),
   ("lem:across", ``CoopMinimumFaces.Filling.across)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`CoopMinimumFaces, `CoopMinimumFaces.Area, `CoopMinimumFaces.AreaCycle, `CoopMinimumFaces.AreaDefs, `CoopMinimumFaces.AreaMonotone, `CoopMinimumFaces.AreaRatio, `CoopMinimumFaces.Atlas, `CoopMinimumFaces.Boundary, `CoopMinimumFaces.Capacity, `CoopMinimumFaces.Coding, `CoopMinimumFaces.CombinatorialMap, `CoopMinimumFaces.Corner, `CoopMinimumFaces.CornerOrder, `CoopMinimumFaces.CutCoding, `CoopMinimumFaces.Cycle, `CoopMinimumFaces.Decode, `CoopMinimumFaces.Defs, `CoopMinimumFaces.DiskDual, `CoopMinimumFaces.Distance, `CoopMinimumFaces.Edges, `CoopMinimumFaces.Encode, `CoopMinimumFaces.ExtractPath, `CoopMinimumFaces.Face, `CoopMinimumFaces.Geodesic, `CoopMinimumFaces.GradientSpace, `CoopMinimumFaces.Graft, `CoopMinimumFaces.Interval, `CoopMinimumFaces.Journey, `CoopMinimumFaces.Leaves, `CoopMinimumFaces.Main, `CoopMinimumFaces.Minimum, `CoopMinimumFaces.Mirror, `CoopMinimumFaces.Opposite, `CoopMinimumFaces.Orbits, `CoopMinimumFaces.Packing, `CoopMinimumFaces.Painting, `CoopMinimumFaces.Parity, `CoopMinimumFaces.Potential, `CoopMinimumFaces.Profiles, `CoopMinimumFaces.Reuse, `CoopMinimumFaces.Roads, `CoopMinimumFaces.Routes, `CoopMinimumFaces.SearchDefs, `CoopMinimumFaces.Shelling, `CoopMinimumFaces.Sides, `CoopMinimumFaces.Solution, `CoopMinimumFaces.Splice, `CoopMinimumFaces.SplitMap, `CoopMinimumFaces.Suppress, `CoopMinimumFaces.Surgery]
  let required : List Name := [`CoopMinimumFaces.normalized_size_bounds, `CoopMinimumFaces.compressed_network, `CoopMinimumFaces.distance_certificate, `CoopMinimumFaces.cut_from_network, `CoopMinimumFaces.network_from_cut, `CoopMinimumFaces.small_realization, `CoopMinimumFaces.certificate_exact, `CoopMinimumFaces.cheapest_sides_are_nested, `CoopMinimumFaces.bounded_faces_iff_bounded_hidden, `CoopMinimumFaces.faces_lower_from_edges, `CoopMinimumFaces.peeling_preserves_distances, `CoopMinimumFaces.peeling_preserves_bands, `CoopMinimumFaces.shelling_routes, `CoopMinimumFaces.paths_give_capacity, `CoopMinimumFaces.network_from_shelling, `CoopMinimumFaces.flat_edge_bound, `CoopMinimumFaces.geodesic_sides, `CoopMinimumFaces.disk_area_with_boundary, `CoopMinimumFaces.disk_area, `CoopMinimumFaces.area_difference, `CoopMinimumFaces.area_monotone, `CoopMinimumFaces.area_comparison, `CoopMinimumFaces.support_lower_bound, `CoopMinimumFaces.cycle_formula, `CoopMinimumFaces.isometric_disk_bound, `CoopMinimumFaces.contracting_disk_bound, `CoopMinimumFaces.annular_transfer, `CoopMinimumFaces.outside_profile_bound, `CoopMinimumFaces.outside_transfer, `CoopMinimumFaces.internal_transfer, `CoopMinimumFaces.cross_test]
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
