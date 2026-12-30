module
public meta import Lean.Elab.Command
import all LogDetAnomalies
import all LogDetAnomalies.Complement
import all LogDetAnomalies.Criterion
import all LogDetAnomalies.Defs
import all LogDetAnomalies.Edge
import all LogDetAnomalies.Expectations
import all LogDetAnomalies.Hazard
import all LogDetAnomalies.Main
import all LogDetAnomalies.Mixture
import all LogDetAnomalies.Network
import all LogDetAnomalies.Openness
import all LogDetAnomalies.Paths
import all LogDetAnomalies.Phase
import all LogDetAnomalies.PointerDefs
import all LogDetAnomalies.Pointers
import all LogDetAnomalies.Prevalence
import all LogDetAnomalies.RouteDefs
import all LogDetAnomalies.Search
import all LogDetAnomalies.SearchDefs
import all LogDetAnomalies.Simultaneous
import all LogDetAnomalies.Slice
import all LogDetAnomalies.Solution
import all LogDetAnomalies.Switches
import all LogDetAnomalies.ZoneDefs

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
  [("lem:graph", ``LogDetAnomalies.literal_network_display),
   ("lem:graph", ``LogDetAnomalies.literal_network_edges),
   ("lem:hazard", ``LogDetAnomalies.survival_bounds),
   ("lem:hazard", ``LogDetAnomalies.hazard_mass),
   ("lem:hazard", ``LogDetAnomalies.early_closed),
   ("lem:hazard", ``LogDetAnomalies.early_bounds),
   ("lem:hazard", ``LogDetAnomalies.stage_bounds),
   ("lem:hazard", ``LogDetAnomalies.root_bounds),
   ("lem:coeff", ``LogDetAnomalies.physical_coefficients),
   ("lem:coeff", ``LogDetAnomalies.physical_gain_bounds),
   ("lem:coeff", ``LogDetAnomalies.routing_identity),
   ("lem:coeff", ``LogDetAnomalies.routing_weights),
   ("lem:coeff", ``LogDetAnomalies.physical_transforms_positive),
   ("lem:coeff", ``LogDetAnomalies.jc_determinant),
   ("lem:coeff", ``LogDetAnomalies.jc_logdet),
   ("lem:coeff", ``LogDetAnomalies.jc_order_iff),
   ("lem:coeff", ``LogDetAnomalies.network_anomaly_iff),
   ("thm:phase", ``LogDetAnomalies.square_decomposition),
   ("thm:phase", ``LogDetAnomalies.no_zone_below_threshold),
   ("thm:phase", ``LogDetAnomalies.zone_exists_iff),
   ("thm:phase", ``LogDetAnomalies.common_inheritance_positive),
   ("thm:phase", ``LogDetAnomalies.correlation_threshold_iff),
   ("thm:phase", ``LogDetAnomalies.correlation_monotone),
   ("thm:phase", ``LogDetAnomalies.network_zone_exists_iff),
   ("thm:phase", ``LogDetAnomalies.network_common_inheritance),
   ("thm:interval", ``LogDetAnomalies.discriminant_positive),
   ("thm:interval", ``LogDetAnomalies.root_factorization),
   ("thm:interval", ``LogDetAnomalies.roots_inside),
   ("thm:interval", ``LogDetAnomalies.full_interval),
   ("thm:interval", ``LogDetAnomalies.interval_width),
   ("thm:interval", ``LogDetAnomalies.network_interval),
   ("thm:coverage", ``LogDetAnomalies.uniform_contrast_bound),
   ("thm:coverage", ``LogDetAnomalies.network_uniform_interval),
   ("thm:coverage", ``LogDetAnomalies.arbitrary_conditional_coverage),
   ("lem:paths", ``LogDetAnomalies.path_bounds),
   ("lem:paths", ``LogDetAnomalies.path_comparison),
   ("lem:paths", ``LogDetAnomalies.path_estimate),
   ("lem:paths", ``LogDetAnomalies.mean_estimate),
   ("lem:paths", ``LogDetAnomalies.mean_positive),
   ("lem:paths", ``LogDetAnomalies.mean_order),
   ("lem:paths", ``LogDetAnomalies.edge_reversal),
   ("lem:pointer", ``LogDetAnomalies.pointer_change),
   ("lem:pointer", ``LogDetAnomalies.splice_pointers),
   ("lem:pointer", ``LogDetAnomalies.route_splice),
   ("lem:weights", ``LogDetAnomalies.law_nonneg),
   ("lem:weights", ``LogDetAnomalies.switch_distribution),
   ("lem:weights", ``LogDetAnomalies.switch_allowed),
   ("lem:weights", ``LogDetAnomalies.forced_hit),
   ("lem:weights", ``LogDetAnomalies.face_gap),
   ("lem:weights", ``LogDetAnomalies.hit_continuous),
   ("lem:weights", ``LogDetAnomalies.interior_gap),
   ("thm:witness", ``LogDetAnomalies.structure_iff),
   ("thm:witness", ``LogDetAnomalies.common_obstruction),
   ("thm:witness", ``LogDetAnomalies.network_structure_iff),
   ("thm:mixture", ``LogDetAnomalies.coordinate_order),
   ("thm:mixture", ``LogDetAnomalies.joint_rates),
   ("thm:mixture", ``LogDetAnomalies.minor_comparison),
   ("thm:mixture", ``LogDetAnomalies.mixture_structure_iff),
   ("thm:slice", ``LogDetAnomalies.inheritance_slice),
   ("thm:slice", ``LogDetAnomalies.slice_distance),
   ("thm:prevalence", ``LogDetAnomalies.strict_path),
   ("thm:prevalence", ``LogDetAnomalies.corner_mean),
   ("thm:prevalence", ``LogDetAnomalies.path_continuous),
   ("thm:prevalence", ``LogDetAnomalies.score_continuous),
   ("thm:prevalence", ``LogDetAnomalies.zone_open),
   ("thm:prevalence", ``LogDetAnomalies.supported_zone),
   ("thm:prevalence", ``LogDetAnomalies.interior_strict),
   ("thm:prevalence", ``LogDetAnomalies.positive_anomaly_iff),
   ("thm:prevalence", ``LogDetAnomalies.positive_reverse),
   ("lem:search", ``LogDetAnomalies.traces_before),
   ("lem:search", ``LogDetAnomalies.traces_below),
   ("lem:search", ``LogDetAnomalies.search_step),
   ("thm:joint", ``LogDetAnomalies.strict_average),
   ("thm:joint", ``LogDetAnomalies.diagonal_mass),
   ("thm:joint", ``LogDetAnomalies.two_comparisons)]

elab "#verify_logdetanomalies" : command => do
  let env ← getEnv
  let included : List Name := [`LogDetAnomalies, `LogDetAnomalies.Complement, `LogDetAnomalies.Criterion, `LogDetAnomalies.Defs, `LogDetAnomalies.Edge, `LogDetAnomalies.Expectations, `LogDetAnomalies.Hazard, `LogDetAnomalies.Main, `LogDetAnomalies.Mixture, `LogDetAnomalies.Network, `LogDetAnomalies.Openness, `LogDetAnomalies.Paths, `LogDetAnomalies.Phase, `LogDetAnomalies.PointerDefs, `LogDetAnomalies.Pointers, `LogDetAnomalies.Prevalence, `LogDetAnomalies.RouteDefs, `LogDetAnomalies.Search, `LogDetAnomalies.SearchDefs, `LogDetAnomalies.Simultaneous, `LogDetAnomalies.Slice, `LogDetAnomalies.Solution, `LogDetAnomalies.Switches, `LogDetAnomalies.ZoneDefs]
  let required : List Name := [`LogDetAnomaliesChallenge.literal_network_display, `LogDetAnomaliesChallenge.literal_network_edges, `LogDetAnomaliesChallenge.survival_bounds, `LogDetAnomaliesChallenge.hazard_mass, `LogDetAnomaliesChallenge.early_closed, `LogDetAnomaliesChallenge.early_bounds, `LogDetAnomaliesChallenge.stage_bounds, `LogDetAnomaliesChallenge.root_bounds, `LogDetAnomaliesChallenge.physical_coefficients, `LogDetAnomaliesChallenge.physical_gain_bounds, `LogDetAnomaliesChallenge.routing_identity, `LogDetAnomaliesChallenge.routing_weights, `LogDetAnomaliesChallenge.physical_transforms_positive, `LogDetAnomaliesChallenge.jc_determinant, `LogDetAnomaliesChallenge.jc_logdet, `LogDetAnomaliesChallenge.jc_order_iff, `LogDetAnomaliesChallenge.network_anomaly_iff, `LogDetAnomaliesChallenge.square_decomposition, `LogDetAnomaliesChallenge.no_zone_below_threshold, `LogDetAnomaliesChallenge.zone_exists_iff, `LogDetAnomaliesChallenge.common_inheritance_positive, `LogDetAnomaliesChallenge.correlation_threshold_iff, `LogDetAnomaliesChallenge.correlation_monotone, `LogDetAnomaliesChallenge.network_zone_exists_iff, `LogDetAnomaliesChallenge.network_common_inheritance, `LogDetAnomaliesChallenge.discriminant_positive, `LogDetAnomaliesChallenge.root_factorization, `LogDetAnomaliesChallenge.roots_inside, `LogDetAnomaliesChallenge.full_interval, `LogDetAnomaliesChallenge.interval_width, `LogDetAnomaliesChallenge.network_interval, `LogDetAnomaliesChallenge.uniform_contrast_bound, `LogDetAnomaliesChallenge.network_uniform_interval, `LogDetAnomaliesChallenge.arbitrary_conditional_coverage, `LogDetAnomaliesChallenge.path_bounds, `LogDetAnomaliesChallenge.path_comparison, `LogDetAnomaliesChallenge.path_estimate, `LogDetAnomaliesChallenge.mean_estimate, `LogDetAnomaliesChallenge.mean_positive, `LogDetAnomaliesChallenge.mean_order, `LogDetAnomaliesChallenge.edge_reversal, `LogDetAnomaliesChallenge.pointer_change, `LogDetAnomaliesChallenge.splice_pointers, `LogDetAnomaliesChallenge.route_splice, `LogDetAnomaliesChallenge.law_nonneg, `LogDetAnomaliesChallenge.switch_distribution, `LogDetAnomaliesChallenge.switch_allowed, `LogDetAnomaliesChallenge.forced_hit, `LogDetAnomaliesChallenge.face_gap, `LogDetAnomaliesChallenge.hit_continuous, `LogDetAnomaliesChallenge.interior_gap, `LogDetAnomaliesChallenge.structure_iff, `LogDetAnomaliesChallenge.common_obstruction, `LogDetAnomaliesChallenge.network_structure_iff, `LogDetAnomaliesChallenge.coordinate_order, `LogDetAnomaliesChallenge.joint_rates, `LogDetAnomaliesChallenge.minor_comparison, `LogDetAnomaliesChallenge.mixture_structure_iff, `LogDetAnomaliesChallenge.inheritance_slice, `LogDetAnomaliesChallenge.slice_distance, `LogDetAnomaliesChallenge.strict_path, `LogDetAnomaliesChallenge.corner_mean, `LogDetAnomaliesChallenge.path_continuous, `LogDetAnomaliesChallenge.score_continuous, `LogDetAnomaliesChallenge.zone_open, `LogDetAnomaliesChallenge.supported_zone, `LogDetAnomaliesChallenge.interior_strict, `LogDetAnomaliesChallenge.positive_anomaly_iff, `LogDetAnomaliesChallenge.positive_reverse, `LogDetAnomaliesChallenge.traces_before, `LogDetAnomaliesChallenge.traces_below, `LogDetAnomaliesChallenge.search_step, `LogDetAnomaliesChallenge.strict_average, `LogDetAnomaliesChallenge.diagonal_mass, `LogDetAnomaliesChallenge.two_comparisons]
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

#verify_logdetanomalies
