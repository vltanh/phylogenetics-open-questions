module
public meta import Lean.Elab.Command
import all GallCoverage
import all GallCoverage.Alignment
import all GallCoverage.Arms
import all GallCoverage.Bits
import all GallCoverage.Capacity
import all GallCoverage.ChainDefs
import all GallCoverage.Colors
import all GallCoverage.Cosets
import all GallCoverage.Coverage
import all GallCoverage.Critical
import all GallCoverage.Deck
import all GallCoverage.Distinguish
import all GallCoverage.Factor
import all GallCoverage.Gall
import all GallCoverage.GuideDefs
import all GallCoverage.Ideal
import all GallCoverage.IdealDefs
import all GallCoverage.Linear
import all GallCoverage.Lower
import all GallCoverage.Marked
import all GallCoverage.Model
import all GallCoverage.Motion
import all GallCoverage.OrbitDefs
import all GallCoverage.Orbits
import all GallCoverage.Padding
import all GallCoverage.Rank
import all GallCoverage.Reduced
import all GallCoverage.Schedule
import all GallCoverage.Seed
import all GallCoverage.SeedDefs
import all GallCoverage.SideDefs
import all GallCoverage.Solution
import all GallCoverage.Star
import all GallCoverage.StarDefs
import all GallCoverage.Switch
import all GallCoverage.SymmetryDefs
import all GallCoverage.TableDefs
import all GallCoverage.TightDefs
import all GallCoverage.Triple
import all GallCoverage.Weighted
import all GallCoverage.Width
import all GallCoverage.WingDefs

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
  [("lem:gall", ``GallCoverageProof.last_pair_swap_invisible),
   ("thm:coverage", ``GallCoverageProof.fixed_hybrid_uniform_coverage),
   ("thm:coverage", ``GallCoverageProof.unknown_hybrid_uniform_coverage),
   ("lem:transfer", ``GallCoverageProof.trinet_encoding_transfers_to_selected_subnetworks),
   ("lem:field", ``GallCoverageProof.triple_color_matching),
   ("lem:partition", ``GallCoverageProof.partition_triple_bound),
   ("thm:triple", ``GallCoverageProof.quadratic_capacity_schedule),
   ("lem:prefix", ``GallCoverageProof.prescribed_prefix_pack),
   ("lem:wings", ``GallCoverageProof.align_wings),
   ("thm:sides", ``GallCoverageProof.side_alignment),
   ("lem:words", ``GallCoverageProof.ordered_sides),
   ("lem:bits", ``GallCoverageProof.orientation_bound),
   ("lem:bits", ``GallCoverageProof.forced_orientation),
   ("lem:partition", ``GallCoverageProof.partition_bound),
   ("lem:colour", ``GallCoverageProof.capacity_coloring),
   ("lem:halving", ``GallCoverageProof.half_step),
   ("thm:align", ``GallCoverageProof.align_all),
   ("thm:coverage", ``GallCoverageProof.allowed_hybrid_uniform_coverage),
   ("lem:critical", ``GallCoverageProof.critical_orbit),
   ("lem:critical", ``GallCoverageProof.distinct_stabilizers),
   ("thm:bounded", ``GallCoverageProof.small_certificates),
   ("thm:threshold", ``GallCoverageProof.uniform_order),
   ("thm:worddeck", ``GallCoverageProof.bounded_word_deck),
   ("lem:cancel", ``GallCoverageProof.unary_recovery),
   ("lem:stem", ``GallCoverageProof.stem_recovery),
   ("thm:factor", ``GallCoverageProof.guide_factorization),
   ("thm:guide", ``GallCoverageProof.guide_criterion),
   ("thm:guide", ``GallCoverageProof.guide_auxiliary),
   ("lem:gall", ``GallCoverageProof.swap_pair),
   ("lem:witness", ``GallCoverageProof.minimal_witness),
   ("thm:ideal", ``GallCoverageProof.ideal_criterion),
   ("lem:transfer", ``GallCoverageProof.width_transfer),
   ("lem:fibre", ``GallCoverageProof.auxiliary_fibres),
   ("thm:score", ``GallCoverageProof.score_criterion),
   ("thm:lower", ``GallCoverageProof.schedule_lower),
   ("lem:marker", ``GallCoverageProof.matching_tips),
   ("lem:marker", ``GallCoverageProof.marked_tree),
   ("lem:motion", ``GallCoverageProof.motion_budget),
   ("lem:motion", ``GallCoverageProof.motion_trace),
   ("thm:tight", ``GallCoverageProof.extra_alignment),
   ("lem:orbit", ``GallCoverageProof.orbit_balance),
   ("lem:channels", ``GallCoverageProof.channel_count),
   ("thm:group", ``GallCoverageProof.generator_symmetry),
   ("lem:pack", ``GallCoverageProof.pad_disjoint),
   ("thm:reduced", ``GallCoverageProof.reduced_word_deck),
   ("thm:reduced", ``GallCoverageProof.sharper_certificates),
   ("lem:words", ``GallCoverageProof.anchor_orders),
   ("lem:extend", ``GallCoverageProof.extend_smaller_deck),
   ("thm:schedule", ``GallCoverageProof.schedule),
   ("lem:seed", ``GallCoverageProof.seed_swap),
   ("lem:seed", ``GallCoverageProof.seed_ambiguity),
   ("lem:seed", ``GallCoverageProof.seed_projection_failure),
   ("lem:signals", ``GallCoverageProof.read_position),
   ("lem:signals", ``GallCoverageProof.read_order),
   ("thm:star", ``GallCoverageProof.star_identifies),
   ("lem:signals", ``GallCoverageProof.tree_ties),
   ("thm:star", ``GallCoverageProof.possible_marker),
   ("thm:star", ``GallCoverageProof.ambiguous_triple),
   ("thm:triple", ``GallCoverageProof.four_square_schedule),
   ("lem:force", ``GallCoverageProof.first_bin_reach),
   ("thm:weighted", ``GallCoverageProof.weighted_coverage),
   ("lem:force", ``GallCoverageProof.capacity_barrier),
   ("thm:threshold", ``GallCoverageProof.threshold_range),
   ("thm:threshold", ``GallCoverageProof.low_levels),
   ("thm:threshold", ``GallCoverageProof.catalogue_criterion),
   ("lem:rank", ``GallCoverageProof.chain_rank),
   ("lem:distinct", ``GallCoverageProof.chain_distinct),
   ("lem:deletion", ``GallCoverageProof.chain_deletion),
   ("thm:linear", ``GallCoverageProof.threshold_linear)]

elab "#verify_coverage" : command => do
  let env ← getEnv
  let included : List Name := [`GallCoverage, `GallCoverage.Alignment, `GallCoverage.Arms, `GallCoverage.Bits, `GallCoverage.Capacity, `GallCoverage.ChainDefs, `GallCoverage.Colors, `GallCoverage.Cosets, `GallCoverage.Coverage, `GallCoverage.Critical, `GallCoverage.Deck, `GallCoverage.Distinguish, `GallCoverage.Factor, `GallCoverage.Gall, `GallCoverage.GuideDefs, `GallCoverage.Ideal, `GallCoverage.IdealDefs, `GallCoverage.Linear, `GallCoverage.Lower, `GallCoverage.Marked, `GallCoverage.Model, `GallCoverage.Motion, `GallCoverage.OrbitDefs, `GallCoverage.Orbits, `GallCoverage.Padding, `GallCoverage.Rank, `GallCoverage.Reduced, `GallCoverage.Schedule, `GallCoverage.Seed, `GallCoverage.SeedDefs, `GallCoverage.SideDefs, `GallCoverage.Solution, `GallCoverage.Star, `GallCoverage.StarDefs, `GallCoverage.Switch, `GallCoverage.SymmetryDefs, `GallCoverage.TableDefs, `GallCoverage.TightDefs, `GallCoverage.Triple, `GallCoverage.Weighted, `GallCoverage.Width, `GallCoverage.WingDefs]
  let required : List Name := [`GallCoverageDraft.last_pair_swap_invisible, `GallCoverageDraft.fixed_hybrid_uniform_coverage, `GallCoverageDraft.unknown_hybrid_uniform_coverage, `GallCoverageDraft.trinet_encoding_transfers_to_selected_subnetworks, `GallCoverageDraft.triple_color_matching, `GallCoverageDraft.partition_triple_bound, `GallCoverageDraft.quadratic_capacity_schedule, `GallCoverageDraft.prescribed_prefix_pack, `GallCoverageDraft.align_wings, `GallCoverageDraft.side_alignment, `GallCoverageDraft.ordered_sides, `GallCoverageDraft.orientation_bound, `GallCoverageDraft.forced_orientation, `GallCoverageDraft.partition_bound, `GallCoverageDraft.capacity_coloring, `GallCoverageDraft.half_step, `GallCoverageDraft.align_all, `GallCoverageDraft.allowed_hybrid_uniform_coverage, `GallCoverageDraft.critical_orbit, `GallCoverageDraft.distinct_stabilizers, `GallCoverageDraft.small_certificates, `GallCoverageDraft.uniform_order, `GallCoverageDraft.bounded_word_deck, `GallCoverageDraft.unary_recovery, `GallCoverageDraft.stem_recovery, `GallCoverageDraft.guide_factorization, `GallCoverageDraft.guide_criterion, `GallCoverageDraft.guide_auxiliary, `GallCoverageDraft.swap_pair, `GallCoverageDraft.minimal_witness, `GallCoverageDraft.ideal_criterion, `GallCoverageDraft.width_transfer, `GallCoverageDraft.auxiliary_fibres, `GallCoverageDraft.score_criterion, `GallCoverageDraft.schedule_lower, `GallCoverageDraft.matching_tips, `GallCoverageDraft.marked_tree, `GallCoverageDraft.motion_budget, `GallCoverageDraft.motion_trace, `GallCoverageDraft.extra_alignment, `GallCoverageDraft.orbit_balance, `GallCoverageDraft.channel_count, `GallCoverageDraft.generator_symmetry, `GallCoverageDraft.pad_disjoint, `GallCoverageDraft.reduced_word_deck, `GallCoverageDraft.sharper_certificates, `GallCoverageDraft.anchor_orders, `GallCoverageDraft.extend_smaller_deck, `GallCoverageDraft.schedule, `GallCoverageDraft.seed_swap, `GallCoverageDraft.seed_ambiguity, `GallCoverageDraft.seed_projection_failure, `GallCoverageDraft.read_position, `GallCoverageDraft.read_order, `GallCoverageDraft.star_identifies, `GallCoverageDraft.tree_ties, `GallCoverageDraft.possible_marker, `GallCoverageDraft.ambiguous_triple, `GallCoverageDraft.four_square_schedule, `GallCoverageDraft.first_bin_reach, `GallCoverageDraft.weighted_coverage, `GallCoverageDraft.capacity_barrier, `GallCoverageDraft.threshold_range, `GallCoverageDraft.low_levels, `GallCoverageDraft.catalogue_criterion, `GallCoverageDraft.chain_rank, `GallCoverageDraft.chain_distinct, `GallCoverageDraft.chain_deletion, `GallCoverageDraft.threshold_linear]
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

#verify_coverage
