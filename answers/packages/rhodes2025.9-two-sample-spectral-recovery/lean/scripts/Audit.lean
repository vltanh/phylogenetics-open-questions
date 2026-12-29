module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SpectralRecovery.Assembly
import all SpectralRecovery.Axes
import all SpectralRecovery.Balance
import all SpectralRecovery.Blocks
import all SpectralRecovery.Boundaries
import all SpectralRecovery.Chronology
import all SpectralRecovery.Clock
import all SpectralRecovery.CommonPath
import all SpectralRecovery.Contact
import all SpectralRecovery.Detection
import all SpectralRecovery.FiniteFiber
import all SpectralRecovery.Funnel
import all SpectralRecovery.Funnels
import all SpectralRecovery.History
import all SpectralRecovery.Hybrid
import all SpectralRecovery.Identification
import all SpectralRecovery.Integration
import all SpectralRecovery.Joint
import all SpectralRecovery.JointLayers
import all SpectralRecovery.Jumps
import all SpectralRecovery.Kernel
import all SpectralRecovery.LayerData
import all SpectralRecovery.Layers
import all SpectralRecovery.Loads
import all SpectralRecovery.Main
import all SpectralRecovery.MarkedData
import all SpectralRecovery.Minimal
import all SpectralRecovery.Mixing
import all SpectralRecovery.Model
import all SpectralRecovery.Moment
import all SpectralRecovery.Observation
import all SpectralRecovery.PacketData
import all SpectralRecovery.Packing
import all SpectralRecovery.Parameters
import all SpectralRecovery.Paths
import all SpectralRecovery.Placement
import all SpectralRecovery.Reading
import all SpectralRecovery.Recovery
import all SpectralRecovery.Rigidity
import all SpectralRecovery.Run
import all SpectralRecovery.Schedule
import all SpectralRecovery.SequenceLaplace
import all SpectralRecovery.SequenceObservation
import all SpectralRecovery.SequenceRecurrence
import all SpectralRecovery.SharedFilters
import all SpectralRecovery.Signal
import all SpectralRecovery.SiteData
import all SpectralRecovery.SiteGraph
import all SpectralRecovery.Spectrum
import all SpectralRecovery.Support
import all SpectralRecovery.Switch
import all SpectralRecovery.SwitchData
import all SpectralRecovery.Tensor
import all SpectralRecovery.TensorData
import all SpectralRecovery.Tracking
import all SpectralRecovery.Transition
import all SpectralRecovery.Trials
import all SpectralRecovery.TripleData
import all SpectralRecovery.Windows
import all SpectralRecovery.Witness
import all SpectralRecovery
import all SpectralRecovery.Solution

/-!
# Axiom and dependency audit

Each library module and the Solution are imported with proof bodies visible.
The audit follows the constants used by every declaration, checks the standard
axiom list and records target dependencies in `.lake/route_deps.tsv`.
-/

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("split_kernel_total", ``SpectralRecovery.Kernel.split_kernel_total),
   ("merge_kernel_total", ``SpectralRecovery.Kernel.merge_kernel_total),
   ("split_mask_is_identity", ``SpectralRecovery.Kernel.split_mask_is_identity),
   ("merge_mask_is_identity", ``SpectralRecovery.Kernel.merge_mask_is_identity),
   ("evolved_invariants", ``SpectralRecovery.Kernel.evolved_invariants),
   ("evolved_hybrid_diagonals", ``SpectralRecovery.Kernel.evolved_hybrid_diagonals),
   ("persistent_diagonal", ``SpectralRecovery.History.persistent_diagonal),
   ("records_from_reachable_births_valid", ``SpectralRecovery.History.records_from_reachable_births_valid),
   ("density_from_actual_histories", ``SpectralRecovery.History.density_from_actual_histories),
   ("evolved", ``SpectralRecovery.Dated.evolved),
   ("persists", ``SpectralRecovery.Dated.persists),
   ("hazard_density", ``SpectralRecovery.Dated.hazard_density),
   ("probability", ``SpectralRecovery.Dated.probability),
   ("finite_power_coefficients_unique", ``SpectralRecovery.finite_power_coefficients_unique),
   ("finite_exp_coefficients_unique_fintype", ``SpectralRecovery.finite_exp_coefficients_unique_fintype),
   ("jc_pair_match_marginal", ``SpectralRecovery.Sequence.jc_pair_match_marginal),
   ("linked_score_moment", ``SpectralRecovery.Sequence.linked_score_moment),
   ("conditional_laplace_sample", ``SpectralRecovery.Sequence.conditional_laplace_sample),
   ("pattern_score_bound", ``SpectralRecovery.Sequence.pattern_score_bound),
   ("mask_moments", ``SpectralRecovery.mask_moments),
   ("edge_sample_integral_formula", ``SpectralRecovery.Sequence.edge_sample_integral_formula),
   ("edge_power_integral", ``SpectralRecovery.edge_power_integral),
   ("profile_power_integral", ``SpectralRecovery.profile_power_integral),
   ("continuous_moments", ``SpectralRecovery.continuous_moments),
   ("clock_moment_unique", ``SpectralRecovery.clock_moment_unique),
   ("all_samples_profile", ``SpectralRecovery.all_samples_profile),
   ("time_iff_spectrum", ``SpectralRecovery.time_iff_spectrum),
   ("same_rates", ``SpectralRecovery.same_rates),
   ("separated_profiles_identifiable", ``SpectralRecovery.separated_profiles_identifiable),
   ("model_derived_profiles_identifiable", ``SpectralRecovery.History.model_derived_profiles_identifiable),
   ("tracked_identification", ``SpectralRecovery.tracked_identification),
   ("recovered_incidence", ``SpectralRecovery.recovered_incidence),
   ("boundary_mass_from_amplitude", ``SpectralRecovery.Hybrid.boundary_mass_from_amplitude),
   ("diagonal_ratio_inverse", ``SpectralRecovery.Hybrid.diagonal_ratio_inverse),
   ("pair_inheritance_injective", ``SpectralRecovery.Hybrid.pair_inheritance_injective),
   ("decode_iff", ``SpectralRecovery.Dated.decode_iff),
   ("time_identification", ``SpectralRecovery.Dated.time_identification),
   ("leafwise_geometry_assembly", ``SpectralRecovery.leafwise_geometry_assembly),
   ("at_most_three_rate_jump_detected", ``SpectralRecovery.at_most_three_rate_jump_detected),
   ("full_support", ``SpectralRecovery.Dated.full_support),
   ("split_jump", ``SpectralRecovery.Dated.split_jump),
   ("join_jump", ``SpectralRecovery.Dated.join_jump),
   ("hybrid_detection", ``SpectralRecovery.Dated.hybrid_detection),
   ("merge_detection", ``SpectralRecovery.Dated.merge_detection),
   ("same_size", ``SpectralRecovery.Dated.same_size),
   ("same_records", ``SpectralRecovery.Dated.same_records),
   ("finite_fiber", ``SpectralRecovery.Dated.finite_fiber),
   ("clearing_identity", ``SpectralRecovery.Sequence.clearing_identity),
   ("factors_zero_of_prefix", ``SpectralRecovery.Sequence.factors_zero_of_prefix),
   ("bounded_endpoint_zero", ``SpectralRecovery.Sequence.bounded_endpoint_zero),
   ("finite_profile_laplace_extension", ``SpectralRecovery.Sequence.finite_profile_laplace_extension),
   ("grouped_determination", ``SpectralRecovery.grouped_determination),
   ("fixed_mask_profile", ``SpectralRecovery.fixed_mask_profile),
   ("masks_iff_spectrum", ``SpectralRecovery.masks_iff_spectrum),
   ("block_identification", ``SpectralRecovery.Dated.block_identification),
   ("mask_event_ages", ``SpectralRecovery.Dated.mask_event_ages),
   ("rescaled_edge_sample", ``SpectralRecovery.Sequence.rescaled_edge_sample),
   ("scale_mask", ``SpectralRecovery.Dated.scale_mask),
   ("unknown_clock", ``SpectralRecovery.Dated.unknown_clock),
   ("cross_profile", ``SpectralRecovery.cross_profile),
   ("first_contact", ``SpectralRecovery.first_contact),
   ("birth_embedding", ``SpectralRecovery.Dated.birth_embedding),
   ("minimal_identification", ``SpectralRecovery.Dated.minimal_identification),
   ("mixing_identification", ``SpectralRecovery.Dated.mixing_identification),
   ("mixing_block", ``SpectralRecovery.Dated.mixing_block),
   ("witnesses", ``SpectralRecovery.Funnel.witnesses),
   ("common_collapse", ``SpectralRecovery.Funnel.common_collapse),
   ("common_examples", ``SpectralRecovery.Funnel.common_examples),
   ("pulse_all_samples", ``SpectralRecovery.Funnel.pulse_all_samples),
   ("graph_checks", ``SpectralRecovery.Switch.graph_checks),
   ("pair_indistinguishable", ``SpectralRecovery.Switch.pair_indistinguishable),
   ("triple_distinguishable", ``SpectralRecovery.Switch.triple_distinguishable),
   ("triple_contrast", ``SpectralRecovery.triple_contrast),
   ("linked_triple", ``SpectralRecovery.linked_triple),
   ("rate_drop", ``SpectralRecovery.Marked.rate_drop),
   ("path_expansion", ``SpectralRecovery.Marked.path_expansion),
   ("axis_fractions", ``SpectralRecovery.Marked.axis_fractions),
   ("axis_identification", ``SpectralRecovery.Marked.axis_identification),
   ("grid_identification", ``SpectralRecovery.Marked.grid_identification),
   ("scores_iff_law", ``SpectralRecovery.Marked.scores_iff_law),
   ("joint_identification", ``SpectralRecovery.Marked.joint_identification),
   ("site_score", ``SpectralRecovery.Switch.site_score),
   ("mode_calendar", ``SpectralRecovery.Switch.mode_calendar),
   ("term_formula", ``SpectralRecovery.Switch.term_formula),
   ("one_site", ``SpectralRecovery.Switch.one_site),
   ("box_coefficients", ``SpectralRecovery.Packets.box_coefficients),
   ("power_coefficients", ``SpectralRecovery.Packets.power_coefficients),
   ("waiting_product", ``SpectralRecovery.Packets.waiting_product),
   ("common_path", ``SpectralRecovery.Packets.common_path),
   ("packet_sizes", ``SpectralRecovery.Packets.packet_sizes),
   ("adjacent_sizes", ``SpectralRecovery.Packets.adjacent_sizes),
   ("packet_order", ``SpectralRecovery.Packets.packet_order),
   ("load_classes", ``SpectralRecovery.Packets.Batch.load_classes),
   ("slope_load", ``SpectralRecovery.Packets.Batch.slope_load),
   ("selected_placements", ``SpectralRecovery.Packets.Plan.selected_placements),
   ("trial_coefficient", ``SpectralRecovery.Packets.Plan.trial_coefficient),
   ("observed_trials", ``SpectralRecovery.Packets.Plan.observed_trials),
   ("matched_transitions", ``SpectralRecovery.Packets.Cover.matched_transitions),
   ("recover_layers", ``SpectralRecovery.Packets.recover_layers),
   ("sequence_curves", ``SpectralRecovery.Packets.sequence_curves),
   ("sequence_layers", ``SpectralRecovery.Packets.sequence_layers)]

meta def solutionResults : List Name :=
  [``SpectralRecoveryChallenge.split_kernel_total,
   ``SpectralRecoveryChallenge.merge_kernel_total,
   ``SpectralRecoveryChallenge.split_mask_is_identity,
   ``SpectralRecoveryChallenge.merge_mask_is_identity,
   ``SpectralRecoveryChallenge.evolved_invariants,
   ``SpectralRecoveryChallenge.evolved_hybrid_diagonals,
   ``SpectralRecoveryChallenge.persistent_diagonal,
   ``SpectralRecoveryChallenge.records_from_reachable_births_valid,
   ``SpectralRecoveryChallenge.density_from_actual_histories,
   ``SpectralRecoveryChallenge.evolved,
   ``SpectralRecoveryChallenge.persists,
   ``SpectralRecoveryChallenge.hazard_density,
   ``SpectralRecoveryChallenge.probability,
   ``SpectralRecoveryChallenge.finite_power_coefficients_unique,
   ``SpectralRecoveryChallenge.finite_exp_coefficients_unique_fintype,
   ``SpectralRecoveryChallenge.jc_pair_match_marginal,
   ``SpectralRecoveryChallenge.linked_score_moment,
   ``SpectralRecoveryChallenge.conditional_laplace_sample,
   ``SpectralRecoveryChallenge.pattern_score_bound,
   ``SpectralRecoveryChallenge.mask_moments,
   ``SpectralRecoveryChallenge.edge_sample_integral_formula,
   ``SpectralRecoveryChallenge.edge_power_integral,
   ``SpectralRecoveryChallenge.profile_power_integral,
   ``SpectralRecoveryChallenge.continuous_moments,
   ``SpectralRecoveryChallenge.clock_moment_unique,
   ``SpectralRecoveryChallenge.all_samples_profile,
   ``SpectralRecoveryChallenge.time_iff_spectrum,
   ``SpectralRecoveryChallenge.same_rates,
   ``SpectralRecoveryChallenge.separated_profiles_identifiable,
   ``SpectralRecoveryChallenge.model_derived_profiles_identifiable,
   ``SpectralRecoveryChallenge.tracked_identification,
   ``SpectralRecoveryChallenge.recovered_incidence,
   ``SpectralRecoveryChallenge.boundary_mass_from_amplitude,
   ``SpectralRecoveryChallenge.diagonal_ratio_inverse,
   ``SpectralRecoveryChallenge.pair_inheritance_injective,
   ``SpectralRecoveryChallenge.decode_iff,
   ``SpectralRecoveryChallenge.time_identification,
   ``SpectralRecoveryChallenge.leafwise_geometry_assembly,
   ``SpectralRecoveryChallenge.at_most_three_rate_jump_detected,
   ``SpectralRecoveryChallenge.full_support,
   ``SpectralRecoveryChallenge.split_jump,
   ``SpectralRecoveryChallenge.join_jump,
   ``SpectralRecoveryChallenge.hybrid_detection,
   ``SpectralRecoveryChallenge.merge_detection,
   ``SpectralRecoveryChallenge.same_size,
   ``SpectralRecoveryChallenge.same_records,
   ``SpectralRecoveryChallenge.finite_fiber,
   ``SpectralRecoveryChallenge.clearing_identity,
   ``SpectralRecoveryChallenge.factors_zero_of_prefix,
   ``SpectralRecoveryChallenge.bounded_endpoint_zero,
   ``SpectralRecoveryChallenge.finite_profile_laplace_extension,
   ``SpectralRecoveryChallenge.grouped_determination,
   ``SpectralRecoveryChallenge.fixed_mask_profile,
   ``SpectralRecoveryChallenge.masks_iff_spectrum,
   ``SpectralRecoveryChallenge.block_identification,
   ``SpectralRecoveryChallenge.mask_event_ages,
   ``SpectralRecoveryChallenge.rescaled_edge_sample,
   ``SpectralRecoveryChallenge.scale_mask,
   ``SpectralRecoveryChallenge.unknown_clock,
   ``SpectralRecoveryChallenge.cross_profile,
   ``SpectralRecoveryChallenge.first_contact,
   ``SpectralRecoveryChallenge.birth_embedding,
   ``SpectralRecoveryChallenge.minimal_identification,
   ``SpectralRecoveryChallenge.mixing_identification,
   ``SpectralRecoveryChallenge.mixing_block,
   ``SpectralRecoveryChallenge.witnesses,
   ``SpectralRecoveryChallenge.common_collapse,
   ``SpectralRecoveryChallenge.common_examples,
   ``SpectralRecoveryChallenge.pulse_all_samples,
   ``SpectralRecoveryChallenge.graph_checks,
   ``SpectralRecoveryChallenge.pair_indistinguishable,
   ``SpectralRecoveryChallenge.triple_distinguishable,
   ``SpectralRecoveryChallenge.triple_contrast,
   ``SpectralRecoveryChallenge.linked_triple,
   ``SpectralRecoveryChallenge.rate_drop,
   ``SpectralRecoveryChallenge.path_expansion,
   ``SpectralRecoveryChallenge.axis_fractions,
   ``SpectralRecoveryChallenge.axis_identification,
   ``SpectralRecoveryChallenge.grid_identification,
   ``SpectralRecoveryChallenge.scores_iff_law,
   ``SpectralRecoveryChallenge.joint_identification,
   ``SpectralRecoveryChallenge.site_score,
   ``SpectralRecoveryChallenge.mode_calendar,
   ``SpectralRecoveryChallenge.term_formula,
   ``SpectralRecoveryChallenge.one_site,
   ``SpectralRecoveryChallenge.box_coefficients,
   ``SpectralRecoveryChallenge.power_coefficients,
   ``SpectralRecoveryChallenge.waiting_product,
   ``SpectralRecoveryChallenge.common_path,
   ``SpectralRecoveryChallenge.packet_sizes,
   ``SpectralRecoveryChallenge.adjacent_sizes,
   ``SpectralRecoveryChallenge.packet_order,
   ``SpectralRecoveryChallenge.load_classes,
   ``SpectralRecoveryChallenge.slope_load,
   ``SpectralRecoveryChallenge.selected_placements,
   ``SpectralRecoveryChallenge.trial_coefficient,
   ``SpectralRecoveryChallenge.observed_trials,
   ``SpectralRecoveryChallenge.matched_transitions,
   ``SpectralRecoveryChallenge.recover_layers,
   ``SpectralRecoveryChallenge.sequence_curves,
   ``SpectralRecoveryChallenge.sequence_layers]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`SpectralRecovery).isPrefixOf m && m != `SpectralRecovery.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results the proof of `root` reaches from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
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

/-- A code span without spaces or commas in the docstring of `c` can be its TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "none" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- Each route lists the docstring labels and dependencies of a numbered result.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
