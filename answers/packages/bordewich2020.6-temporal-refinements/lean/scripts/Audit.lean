module
public meta import Lean.Elab.Command
import all TemporalRefinement
import all TemporalRefinement.Algorithm
import all TemporalRefinement.Anchors
import all TemporalRefinement.Arity
import all TemporalRefinement.Attach
import all TemporalRefinement.Binary
import all TemporalRefinement.Bounds
import all TemporalRefinement.Certificates
import all TemporalRefinement.Chart
import all TemporalRefinement.Choices
import all TemporalRefinement.Clashes
import all TemporalRefinement.Clusters
import all TemporalRefinement.Construction
import all TemporalRefinement.Cost
import all TemporalRefinement.Crossings
import all TemporalRefinement.Defs
import all TemporalRefinement.Detach
import all TemporalRefinement.Donors
import all TemporalRefinement.Endpoint
import all TemporalRefinement.Exponent
import all TemporalRefinement.Fans
import all TemporalRefinement.Forced
import all TemporalRefinement.Fresh
import all TemporalRefinement.Hub
import all TemporalRefinement.Impurity
import all TemporalRefinement.Lanes
import all TemporalRefinement.Latest
import all TemporalRefinement.Locality
import all TemporalRefinement.Markers
import all TemporalRefinement.Necessity
import all TemporalRefinement.Observed
import all TemporalRefinement.Patterns
import all TemporalRefinement.Peel
import all TemporalRefinement.Pieces
import all TemporalRefinement.Projection
import all TemporalRefinement.Radius
import all TemporalRefinement.Recovery
import all TemporalRefinement.Resources
import all TemporalRefinement.Results
import all TemporalRefinement.Rim
import all TemporalRefinement.Routes
import all TemporalRefinement.Rows
import all TemporalRefinement.Search
import all TemporalRefinement.Shape
import all TemporalRefinement.Skeleton
import all TemporalRefinement.Solution
import all TemporalRefinement.Splice
import all TemporalRefinement.Star
import all TemporalRefinement.Statements
import all TemporalRefinement.Strips
import all TemporalRefinement.Sweep
import all TemporalRefinement.Switchings
import all TemporalRefinement.Tape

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
  [("lem:events", ``TemporalRefinement.temporal_iff),
   ("lem:events", ``TemporalRefinement.written_witness),
   ("lem:free", ``TemporalRefinement.shared_safe),
   ("lem:skeleton", ``TemporalRefinement.Supports.shortfall),
   ("lem:skeleton", ``TemporalRefinement.Supports.sparse),
   ("lem:skeleton", ``TemporalRefinement.Supports.clean),
   ("lem:cross", ``TemporalRefinement.cross_bound),
   ("lem:cross", ``TemporalRefinement.forced_loss),
   ("lem:cut", ``TemporalRefinement.separated),
   ("lem:cut", ``TemporalRefinement.cut_reduces),
   ("lem:cut", ``TemporalRefinement.repair_ok),
   ("lem:chart", ``TemporalRefinement.chart_exists),
   ("lem:chart", ``TemporalRefinement.chart_size),
   ("lem:ends", ``TemporalRefinement.near_count),
   ("lem:ends", ``TemporalRefinement.first_at_end),
   ("lem:pieces", ``TemporalRefinement.Chart.extreme_hit),
   ("lem:pieces", ``TemporalRefinement.Chart.unique_rise),
   ("lem:sweep", ``TemporalRefinement.sweep_finds),
   ("lem:sweep", ``TemporalRefinement.menu_bound),
   ("lem:sweep", ``TemporalRefinement.sweep_fuel),
   ("lem:sweep", ``TemporalRefinement.trial_count),
   ("lem:sweep", ``TemporalRefinement.pattern),
   ("lem:branch", ``TemporalRefinement.cheapest_le),
   ("lem:branch", ``TemporalRefinement.options_bound),
   ("lem:branch", ``TemporalRefinement.rank_branch),
   ("thm:rank", ``TemporalRefinement.rank_search),
   ("thm:rank", ``TemporalRefinement.optimal_network),
   ("thm:rank", ``TemporalRefinement.rank_work),
   ("thm:rank", ``TemporalRefinement.rank_construction),
   ("thm:rank", ``TemporalRefinement.total_le),
   ("lem:cost", ``TemporalRefinement.work_prim),
   ("lem:cost", ``TemporalRefinement.trial_prim),
   ("lem:cost", ``TemporalRefinement.resources_le),
   ("lem:cost", ``TemporalRefinement.trial_power),
   ("lem:cost", ``TemporalRefinement.work_power),
   ("lem:cost", ``TemporalRefinement.total_power),
   ("lem:cost", ``TemporalRefinement.factor_power),
   ("cor:tape", ``TemporalRefinement.tape_bound),
   ("cor:tape", ``TemporalRefinement.binary_oracle),
   ("cor:tape", ``TemporalRefinement.fpt_resolutions),
   ("cor:tape", ``TemporalRefinement.fpt_depth),
   ("lem:mark", ``TemporalRefinement.marker_sets),
   ("lem:mark", ``TemporalRefinement.bottom_cap),
   ("lem:depth", ``TemporalRefinement.bottom_below),
   ("lem:depth", ``TemporalRefinement.polytomy_cap),
   ("lem:depth", ``TemporalRefinement.depth_bound_from_bottom_cap),
   ("lem:width", ``TemporalRefinement.width_degree),
   ("lem:width", ``TemporalRefinement.width_binary),
   ("lem:width", ``TemporalRefinement.width_resolutions),
   ("lem:local", ``TemporalRefinement.trace_groups),
   ("lem:local", ``TemporalRefinement.first_local),
   ("lem:local", ``TemporalRefinement.branching_bound),
   ("lem:sw", ``TemporalRefinement.parent_choice_bound),
   ("lem:sw", ``TemporalRefinement.switching_count_valid),
   ("lem:sw", ``TemporalRefinement.switching_cover_bound),
   ("lem:binary", ``TemporalRefinement.switching_binary),
   ("lem:binary", ``TemporalRefinement.switching_resolution),
   ("lem:lists", ``TemporalRefinement.search_nodes_eq_sum),
   ("lem:lists", ``TemporalRefinement.bounded_choice_certificate),
   ("lem:lists", ``TemporalRefinement.profile_certificate_from_lists),
   ("thm:negative", ``TemporalRefinement.certificate),
   ("lem:star", ``TemporalRefinement.star_center_cover_card),
   ("lem:star", ``TemporalRefinement.star_donor_cover_card),
   ("lem:star", ``TemporalRefinement.star_donor_cover_three),
   ("lem:star", ``TemporalRefinement.star_first_pick_exceeds_binary_cap),
   ("thm:star", ``TemporalRefinement.star_optimum),
   ("thm:star", ``TemporalRefinement.star_binary_obstruction)]

elab "#audit_temporal" : command => do
  let env ← getEnv
  let included : List Name := [`TemporalRefinement, `TemporalRefinement.Algorithm, `TemporalRefinement.Anchors, `TemporalRefinement.Arity, `TemporalRefinement.Attach, `TemporalRefinement.Binary, `TemporalRefinement.Bounds, `TemporalRefinement.Certificates, `TemporalRefinement.Chart, `TemporalRefinement.Choices, `TemporalRefinement.Clashes, `TemporalRefinement.Clusters, `TemporalRefinement.Construction, `TemporalRefinement.Cost, `TemporalRefinement.Crossings, `TemporalRefinement.Defs, `TemporalRefinement.Detach, `TemporalRefinement.Donors, `TemporalRefinement.Endpoint, `TemporalRefinement.Exponent, `TemporalRefinement.Fans, `TemporalRefinement.Forced, `TemporalRefinement.Fresh, `TemporalRefinement.Hub, `TemporalRefinement.Impurity, `TemporalRefinement.Lanes, `TemporalRefinement.Latest, `TemporalRefinement.Locality, `TemporalRefinement.Markers, `TemporalRefinement.Necessity, `TemporalRefinement.Observed, `TemporalRefinement.Patterns, `TemporalRefinement.Peel, `TemporalRefinement.Pieces, `TemporalRefinement.Projection, `TemporalRefinement.Radius, `TemporalRefinement.Recovery, `TemporalRefinement.Resources, `TemporalRefinement.Results, `TemporalRefinement.Rim, `TemporalRefinement.Routes, `TemporalRefinement.Rows, `TemporalRefinement.Search, `TemporalRefinement.Shape, `TemporalRefinement.Skeleton, `TemporalRefinement.Solution, `TemporalRefinement.Splice, `TemporalRefinement.Star, `TemporalRefinement.Statements, `TemporalRefinement.Strips, `TemporalRefinement.Sweep, `TemporalRefinement.Switchings, `TemporalRefinement.Tape]
  let required : List Name := [`TemporalRefinementChallenge.temporal_iff, `TemporalRefinementChallenge.written_witness, `TemporalRefinementChallenge.shared_safe, `TemporalRefinementChallenge.shortfall, `TemporalRefinementChallenge.sparse, `TemporalRefinementChallenge.clean, `TemporalRefinementChallenge.cross_bound, `TemporalRefinementChallenge.forced_loss, `TemporalRefinementChallenge.separated, `TemporalRefinementChallenge.cut_reduces, `TemporalRefinementChallenge.repair_ok, `TemporalRefinementChallenge.chart_exists, `TemporalRefinementChallenge.chart_size, `TemporalRefinementChallenge.near_count, `TemporalRefinementChallenge.first_at_end, `TemporalRefinementChallenge.extreme_hit, `TemporalRefinementChallenge.unique_rise, `TemporalRefinementChallenge.sweep_finds, `TemporalRefinementChallenge.menu_bound, `TemporalRefinementChallenge.sweep_fuel, `TemporalRefinementChallenge.trial_count, `TemporalRefinementChallenge.pattern, `TemporalRefinementChallenge.cheapest_le, `TemporalRefinementChallenge.options_bound, `TemporalRefinementChallenge.rank_branch, `TemporalRefinementChallenge.rank_search, `TemporalRefinementChallenge.optimal_network, `TemporalRefinementChallenge.rank_work, `TemporalRefinementChallenge.rank_construction, `TemporalRefinementChallenge.total_le, `TemporalRefinementChallenge.work_prim, `TemporalRefinementChallenge.trial_prim, `TemporalRefinementChallenge.resources_le, `TemporalRefinementChallenge.trial_power, `TemporalRefinementChallenge.work_power, `TemporalRefinementChallenge.total_power, `TemporalRefinementChallenge.factor_power, `TemporalRefinementChallenge.tape_bound, `TemporalRefinementChallenge.binary_oracle, `TemporalRefinementChallenge.fpt_resolutions, `TemporalRefinementChallenge.fpt_depth, `TemporalRefinementChallenge.marker_sets, `TemporalRefinementChallenge.bottom_cap, `TemporalRefinementChallenge.bottom_below, `TemporalRefinementChallenge.polytomy_cap, `TemporalRefinementChallenge.depth_bound_from_bottom_cap, `TemporalRefinementChallenge.width_degree, `TemporalRefinementChallenge.width_binary, `TemporalRefinementChallenge.width_resolutions, `TemporalRefinementChallenge.trace_groups, `TemporalRefinementChallenge.first_local, `TemporalRefinementChallenge.branching_bound, `TemporalRefinementChallenge.parent_choice_bound, `TemporalRefinementChallenge.switching_count_valid, `TemporalRefinementChallenge.switching_cover_bound, `TemporalRefinementChallenge.switching_binary, `TemporalRefinementChallenge.switching_resolution, `TemporalRefinementChallenge.search_nodes_eq_sum, `TemporalRefinementChallenge.bounded_choice_certificate, `TemporalRefinementChallenge.profile_certificate_from_lists, `TemporalRefinementChallenge.certificate, `TemporalRefinementChallenge.star_center_cover_card, `TemporalRefinementChallenge.star_donor_cover_card, `TemporalRefinementChallenge.star_donor_cover_three, `TemporalRefinementChallenge.star_first_pick_exceeds_binary_cap, `TemporalRefinementChallenge.star_optimum, `TemporalRefinementChallenge.star_binary_obstruction]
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

#audit_temporal
