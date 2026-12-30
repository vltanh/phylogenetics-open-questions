module
public meta import Lean.Elab.Command
import all IndependentSwitching
import all IndependentSwitching.Calibration
import all IndependentSwitching.Defs
import all IndependentSwitching.HalfConjugacy
import all IndependentSwitching.HalfRates
import all IndependentSwitching.Histories
import all IndependentSwitching.Landmarks
import all IndependentSwitching.Main
import all IndependentSwitching.Mutation
import all IndependentSwitching.NamedRates
import all IndependentSwitching.Radix
import all IndependentSwitching.RateRecovery
import all IndependentSwitching.Separation
import all IndependentSwitching.Solution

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
  [("lem:resolution", ``IndependentSwitching.resolution_affine),
   ("lem:resolution", ``IndependentSwitching.resolution_signal),
   ("lem:path", ``IndependentSwitching.path_channel_total),
   ("lem:path", ``IndependentSwitching.path_channel_contrast),
   ("lem:path", ``IndependentSwitching.pair_law_contrast),
   ("lem:tests", ``IndependentSwitching.pair_kind_test),
   ("lem:tests", ``IndependentSwitching.pair_signal_pos),
   ("lem:tests", ``IndependentSwitching.hybrid_orientation),
   ("thm:unique", ``IndependentSwitching.ordered_history_unique),
   ("thm:generic", ``IndependentSwitching.pair_polynomial),
   ("thm:generic", ``IndependentSwitching.generic_history_recovery),
   ("thm:generic", ``IndependentSwitching.single_site_history_recovery),
   ("thm:radix", ``IndependentSwitching.radial_extension),
   ("thm:radix", ``IndependentSwitching.explicit_history_recovery),
   ("thm:rational", ``IndependentSwitching.rational_extension),
   ("thm:rational", ``IndependentSwitching.rational_history_recovery),
   ("thm:rational", ``IndependentSwitching.rational_mass_collision),
   ("thm:unknown", ``IndependentSwitching.unknown_fidelity),
   ("lem:moment", ``IndependentSwitching.two_site_moment),
   ("lem:moment", ``IndependentSwitching.score_ignores_flip),
   ("lem:residual", ``IndependentSwitching.residual_factor),
   ("lem:residual", ``IndependentSwitching.residual_positive),
   ("thm:named", ``IndependentSwitching.named_rates),
   ("cor:landmarks", ``IndependentSwitching.landmark_rates),
   ("thm:product", ``IndependentSwitching.product_moment),
   ("thm:product", ``IndependentSwitching.emission_normalized),
   ("thm:product", ``IndependentSwitching.block_mass_normalized),
   ("thm:dual", ``IndependentSwitching.dual_score),
   ("thm:dual", ``IndependentSwitching.centered_factor_bound),
   ("thm:dual", ``IndependentSwitching.product_score_bound),
   ("thm:dual", ``IndependentSwitching.conditional_score_bound),
   ("thm:dual", ``IndependentSwitching.dual_expectation),
   ("thm:perturb", ``IndependentSwitching.score_perturbation),
   ("thm:perturb", ``IndependentSwitching.centered_score_perturbation),
   ("thm:l1", ``IndependentSwitching.observable_l1_error),
   ("thm:threshold", ``IndependentSwitching.noisy_support_threshold),
   ("thm:threshold", ``IndependentSwitching.support_threshold),
   ("thm:budget", ``IndependentSwitching.heterogeneous_switch_budget),
   ("thm:budget", ``IndependentSwitching.independent_change_budget),
   ("thm:budget", ``IndependentSwitching.independent_initial_mass),
   ("thm:budget", ``IndependentSwitching.independent_law_exists),
   ("thm:budget", ``IndependentSwitching.independent_change_exact),
   ("thm:rm", ``IndependentSwitching.uniform_parent_choices),
   ("thm:rm", ``IndependentSwitching.xor_state_zero),
   ("thm:rm", ``IndependentSwitching.vertex_switch_budget),
   ("thm:rm", ``IndependentSwitching.rm_support_recovery),
   ("thm:rm", ``IndependentSwitching.vertex_no_switch),
   ("thm:rm", ``IndependentSwitching.rm_exact),
   ("thm:square", ``IndependentSwitching.cube_transition_mask),
   ("thm:square", ``IndependentSwitching.cube_transition_square),
   ("thm:square", ``IndependentSwitching.squared_rate_range),
   ("thm:interval", ``IndependentSwitching.cube_interval_le),
   ("thm:interval", ``IndependentSwitching.cube_interval_iff),
   ("thm:cube", ``IndependentSwitching.square_edge_iff),
   ("thm:cube", ``IndependentSwitching.cube_flip_injective),
   ("thm:cube", ``IndependentSwitching.square_coordinate_test),
   ("thm:rate", ``IndependentSwitching.edge_rate_recovers),
   ("thm:rigidity", ``IndependentSwitching.switching_cube_iff),
   ("thm:rigidity", ``IndependentSwitching.switching_rates_identifiable),
   ("thm:fairfactor", ``IndependentSwitching.half_kernel_formula),
   ("thm:halfquotient", ``IndependentSwitching.half_rows_iff),
   ("thm:halfquotient", ``IndependentSwitching.half_class_size),
   ("thm:halfquotient", ``IndependentSwitching.half_aggregate),
   ("thm:allrates", ``IndependentSwitching.all_interior_rates_identifiable),
   ("thm:boundary", ``IndependentSwitching.shear_involutive),
   ("thm:boundary", ``IndependentSwitching.boundary_kernels_conjugate),
   ("thm:boundary", ``IndependentSwitching.boundary_rates_not_equivalent)]

elab "#verify_independentswitching" : command => do
  let env ← getEnv
  let included : List Name := [`IndependentSwitching,
    `IndependentSwitching.Calibration,
    `IndependentSwitching.Defs,
    `IndependentSwitching.HalfConjugacy,
    `IndependentSwitching.HalfRates,
    `IndependentSwitching.Histories,
    `IndependentSwitching.Landmarks,
    `IndependentSwitching.Main,
    `IndependentSwitching.Mutation,
    `IndependentSwitching.NamedRates,
    `IndependentSwitching.Radix,
    `IndependentSwitching.RateRecovery,
    `IndependentSwitching.Separation,
    `IndependentSwitching.Solution]
  let required : List Name := [`IndependentSwitchingChallenge.resolution_affine,
    `IndependentSwitchingChallenge.resolution_signal,
    `IndependentSwitchingChallenge.path_channel_total,
    `IndependentSwitchingChallenge.path_channel_contrast,
    `IndependentSwitchingChallenge.pair_law_contrast,
    `IndependentSwitchingChallenge.pair_kind_test,
    `IndependentSwitchingChallenge.pair_signal_pos,
    `IndependentSwitchingChallenge.hybrid_orientation,
    `IndependentSwitchingChallenge.ordered_history_unique,
    `IndependentSwitchingChallenge.pair_polynomial,
    `IndependentSwitchingChallenge.generic_history_recovery,
    `IndependentSwitchingChallenge.single_site_history_recovery,
    `IndependentSwitchingChallenge.radial_extension,
    `IndependentSwitchingChallenge.explicit_history_recovery,
    `IndependentSwitchingChallenge.rational_extension,
    `IndependentSwitchingChallenge.rational_history_recovery,
    `IndependentSwitchingChallenge.rational_mass_collision,
    `IndependentSwitchingChallenge.unknown_fidelity,
    `IndependentSwitchingChallenge.two_site_moment,
    `IndependentSwitchingChallenge.score_ignores_flip,
    `IndependentSwitchingChallenge.residual_factor,
    `IndependentSwitchingChallenge.residual_positive,
    `IndependentSwitchingChallenge.named_rates,
    `IndependentSwitchingChallenge.landmark_rates,
    `IndependentSwitchingChallenge.product_moment,
    `IndependentSwitchingChallenge.emission_normalized,
    `IndependentSwitchingChallenge.block_mass_normalized,
    `IndependentSwitchingChallenge.dual_score,
    `IndependentSwitchingChallenge.centered_factor_bound,
    `IndependentSwitchingChallenge.product_score_bound,
    `IndependentSwitchingChallenge.conditional_score_bound,
    `IndependentSwitchingChallenge.dual_expectation,
    `IndependentSwitchingChallenge.score_perturbation,
    `IndependentSwitchingChallenge.centered_score_perturbation,
    `IndependentSwitchingChallenge.observable_l1_error,
    `IndependentSwitchingChallenge.noisy_support_threshold,
    `IndependentSwitchingChallenge.support_threshold,
    `IndependentSwitchingChallenge.heterogeneous_switch_budget,
    `IndependentSwitchingChallenge.independent_change_budget,
    `IndependentSwitchingChallenge.independent_initial_mass,
    `IndependentSwitchingChallenge.independent_law_exists,
    `IndependentSwitchingChallenge.independent_change_exact,
    `IndependentSwitchingChallenge.uniform_parent_choices,
    `IndependentSwitchingChallenge.xor_state_zero,
    `IndependentSwitchingChallenge.vertex_switch_budget,
    `IndependentSwitchingChallenge.rm_support_recovery,
    `IndependentSwitchingChallenge.vertex_no_switch,
    `IndependentSwitchingChallenge.rm_exact,
    `IndependentSwitchingChallenge.cube_transition_mask,
    `IndependentSwitchingChallenge.cube_transition_square,
    `IndependentSwitchingChallenge.squared_rate_range,
    `IndependentSwitchingChallenge.cube_interval_le,
    `IndependentSwitchingChallenge.cube_interval_iff,
    `IndependentSwitchingChallenge.square_edge_iff,
    `IndependentSwitchingChallenge.cube_flip_injective,
    `IndependentSwitchingChallenge.square_coordinate_test,
    `IndependentSwitchingChallenge.edge_rate_recovers,
    `IndependentSwitchingChallenge.switching_cube_iff,
    `IndependentSwitchingChallenge.switching_rates_identifiable,
    `IndependentSwitchingChallenge.half_kernel_formula,
    `IndependentSwitchingChallenge.half_rows_iff,
    `IndependentSwitchingChallenge.half_class_size,
    `IndependentSwitchingChallenge.half_aggregate,
    `IndependentSwitchingChallenge.all_interior_rates_identifiable,
    `IndependentSwitchingChallenge.shear_involutive,
    `IndependentSwitchingChallenge.boundary_kernels_conjugate,
    `IndependentSwitchingChallenge.boundary_rates_not_equivalent]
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

#verify_independentswitching
