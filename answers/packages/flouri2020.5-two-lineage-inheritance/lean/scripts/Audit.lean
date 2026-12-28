module
public meta import Lean.Elab.Command
import all InheritanceMoments
import all InheritanceMoments.AuxDefs
import all InheritanceMoments.Beta
import all InheritanceMoments.Bounds
import all InheritanceMoments.Compression
import all InheritanceMoments.Defs
import all InheritanceMoments.Design
import all InheritanceMoments.DesignDefs
import all InheritanceMoments.Engine
import all InheritanceMoments.EngineDefs
import all InheritanceMoments.Epoch
import all InheritanceMoments.EpochDefs
import all InheritanceMoments.ExtendedDefs
import all InheritanceMoments.Flags
import all InheritanceMoments.Genealogy
import all InheritanceMoments.Interior
import all InheritanceMoments.Joint
import all InheritanceMoments.LawDefs
import all InheritanceMoments.Main
import all InheritanceMoments.Mixture
import all InheritanceMoments.MixtureDefs
import all InheritanceMoments.Moments
import all InheritanceMoments.Population
import all InheritanceMoments.PopulationDefs
import all InheritanceMoments.Profiles
import all InheritanceMoments.Pulse
import all InheritanceMoments.SiteDefs
import all InheritanceMoments.Sites
import all InheritanceMoments.Solution
import all InheritanceMoments.Substitution
import all InheritanceMoments.Tree
import all InheritanceMoments.TreeDefs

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
  [("thm:counts", ``InheritanceMoments.integrable_continuous),
   ("thm:counts", ``InheritanceMoments.moment_zero),
   ("thm:counts", ``InheritanceMoments.mixedMoment_zero_right),
   ("thm:counts", ``InheritanceMoments.mixedMoment_step),
   ("thm:counts", ``InheritanceMoments.mixedMoment_eq_of_sameMoments),
   ("thm:counts", ``InheritanceMoments.sameMoments_of_exact_mixed),
   ("thm:counts", ``InheritanceMoments.countMass_eq),
   ("thm:counts", ``InheritanceMoments.counts_iff_moments),
   ("thm:counts", ``InheritanceMoments.countProbability_nonneg),
   ("thm:counts", ``InheritanceMoments.countProbability_total),
   ("thm:counts", ``InheritanceMoments.countMass_nonneg),
   ("thm:counts", ``InheritanceMoments.countMass_total),
   ("lem:flags", ``InheritanceMoments.flag_size),
   ("lem:flags", ``InheritanceMoments.flag_probability),
   ("lem:flags", ``InheritanceMoments.flag_total),
   ("lem:flags", ``InheritanceMoments.flag_average),
   ("thm:bridge", ``InheritanceMoments.routingAverage_eq),
   ("thm:bridge", ``InheritanceMoments.routingAverage_eq_of_sameMoments),
   ("thm:bridge", ``InheritanceMoments.genealogyAverage_eq),
   ("thm:bridge", ``InheritanceMoments.genealogyAverage_eq_of_sameMoments),
   ("lem:joint", ``InheritanceMoments.monomial_nonneg),
   ("lem:joint", ``InheritanceMoments.monomial_add),
   ("lem:joint", ``InheritanceMoments.monomial_continuous),
   ("lem:joint", ``InheritanceMoments.monomial_integrable),
   ("lem:joint", ``InheritanceMoments.joint_nonneg),
   ("lem:joint", ``InheritanceMoments.joint_independent),
   ("lem:joint", ``InheritanceMoments.average_expansion),
   ("lem:joint", ``InheritanceMoments.product_expansion),
   ("lem:joint", ``InheritanceMoments.independent_equivalence),
   ("lem:beta", ``InheritanceMoments.beta_density),
   ("lem:beta", ``InheritanceMoments.beta_integral),
   ("lem:beta", ``InheritanceMoments.beta_shift),
   ("lem:beta", ``InheritanceMoments.beta_mixed),
   ("lem:beta", ``InheritanceMoments.beta_left),
   ("lem:beta", ``InheritanceMoments.beta_right),
   ("lem:beta", ``InheritanceMoments.beta_recurrence),
   ("lem:beta", ``InheritanceMoments.fixed_mixed),
   ("lem:mixture", ``InheritanceMoments.mixture_probability),
   ("lem:mixture", ``InheritanceMoments.mixture_moment),
   ("lem:sites", ``InheritanceMoments.sign_product),
   ("lem:sites", ``InheritanceMoments.character_product),
   ("lem:sites", ``InheritanceMoments.character_identity),
   ("lem:sites", ``InheritanceMoments.character_sum),
   ("lem:sites", ``InheritanceMoments.character_orthogonal),
   ("lem:sites", ``InheritanceMoments.substitution_split),
   ("lem:sites", ``InheritanceMoments.substitution_stochastic),
   ("lem:sites", ``InheritanceMoments.substitution_eigen),
   ("lem:sites", ``InheritanceMoments.active_subadditive),
   ("lem:blocks", ``InheritanceMoments.block_product),
   ("lem:blocks", ``InheritanceMoments.block_loss),
   ("lem:blocks", ``InheritanceMoments.block_eigen),
   ("lem:blocks", ``InheritanceMoments.uniform_root),
   ("lem:blocks", ``InheritanceMoments.block_orthogonal),
   ("lem:blocks", ``InheritanceMoments.inversion),
   ("lem:blocks", ``InheritanceMoments.root_character),
   ("lem:blocks", ``InheritanceMoments.forced_mode),
   ("thm:tree", ``InheritanceMoments.tree_eigen),
   ("thm:tree", ``InheritanceMoments.tree_character),
   ("lem:profile", ``InheritanceMoments.profile_sum),
   ("lem:profile", ``InheritanceMoments.profile_convolution),
   ("lem:drop", ``InheritanceMoments.one_merge_drop),
   ("lem:drop", ``InheritanceMoments.merger_loss),
   ("lem:wait", ``InheritanceMoments.wait_mode),
   ("lem:wait", ``InheritanceMoments.root_mode),
   ("lem:wait", ``InheritanceMoments.evaluate_append),
   ("lem:wait", ``InheritanceMoments.evaluate_cons),
   ("lem:wait", ``InheritanceMoments.evaluate_continuous),
   ("lem:wait", ``InheritanceMoments.evaluate_flat),
   ("lem:wait", ``InheritanceMoments.wait_add),
   ("lem:wait", ``InheritanceMoments.lift_modes),
   ("thm:epoch", ``InheritanceMoments.spectral_bound),
   ("thm:epoch", ``InheritanceMoments.spectrum_exact),
   ("lem:layers", ``InheritanceMoments.atom_product),
   ("lem:layers", ``InheritanceMoments.route_action),
   ("lem:layers", ``InheritanceMoments.read_merge),
   ("lem:layers", ``InheritanceMoments.read_waves),
   ("lem:layers", ``InheritanceMoments.time_action),
   ("lem:layers", ``InheritanceMoments.extend_value),
   ("lem:layers", ``InheritanceMoments.run_exact),
   ("lem:layers", ``InheritanceMoments.layer_expansion),
   ("thm:msci", ``InheritanceMoments.msci_average),
   ("thm:msci", ``InheritanceMoments.mixture_layers),
   ("thm:msci", ``InheritanceMoments.layers_continuous),
   ("thm:msci", ``InheritanceMoments.msci_dna),
   ("lem:shift", ``InheritanceMoments.folded_label),
   ("lem:shift", ``InheritanceMoments.grouped_label),
   ("lem:shift", ``InheritanceMoments.character_shift),
   ("lem:shift", ``InheritanceMoments.translate_character),
   ("lem:shift", ``InheritanceMoments.shift_involution),
   ("lem:shift", ``InheritanceMoments.substitution_increment),
   ("lem:shift", ``InheritanceMoments.transform_shift),
   ("lem:shift", ``InheritanceMoments.branch_transform),
   ("lem:shift", ``InheritanceMoments.ancestral_transform),
   ("lem:shift", ``InheritanceMoments.branch_at_mode),
   ("lem:exchange", ``InheritanceMoments.transform_add),
   ("lem:exchange", ``InheritanceMoments.transform_list),
   ("lem:exchange", ``InheritanceMoments.transform_continuous_iff),
   ("lem:exchange", ``InheritanceMoments.transform_interval),
   ("lem:exchange", ``InheritanceMoments.transform_integral),
   ("lem:epochs", ``InheritanceMoments.positive_root),
   ("lem:epochs", ``InheritanceMoments.root_transform),
   ("lem:epochs", ``InheritanceMoments.merger_continuous),
   ("lem:epochs", ``InheritanceMoments.epoch_transform),
   ("thm:direct", ``InheritanceMoments.stage_transform),
   ("thm:direct", ``InheritanceMoments.population_transform),
   ("thm:direct", ``InheritanceMoments.msci_nucleotides),
   ("lem:posterior", ``InheritanceMoments.posterior_total),
   ("lem:posterior", ``InheritanceMoments.outside_eq),
   ("lem:posterior", ``InheritanceMoments.posterior_moment),
   ("lem:bands", ``InheritanceMoments.taylor_enclosure),
   ("lem:bands", ``InheritanceMoments.outward_enclosure),
   ("lem:bands", ``InheritanceMoments.signed_enclosure),
   ("lem:bands", ``InheritanceMoments.product_enclosure),
   ("lem:bands", ``InheritanceMoments.double_enclosure),
   ("lem:bands", ``InheritanceMoments.quotient_enclosure),
   ("lem:bands", ``InheritanceMoments.sum_enclosure),
   ("lem:bands", ``InheritanceMoments.variance_enclosure),
   ("lem:moment", ``InheritanceMoments.integral_quadratic),
   ("lem:moment", ``InheritanceMoments.moment_nonneg),
   ("lem:moment", ``InheritanceMoments.mean_le_one),
   ("lem:moment", ``InheritanceMoments.second_le_mean),
   ("lem:moment", ``InheritanceMoments.variance_eq_integral),
   ("lem:moment", ``InheritanceMoments.variance_nonneg),
   ("lem:moment", ``InheritanceMoments.mean_sq_le_second),
   ("lem:pulse", ``InheritanceMoments.sum_history),
   ("lem:pulse", ``InheritanceMoments.historyWeight_total),
   ("lem:pulse", ``InheritanceMoments.historyWeight_nonneg),
   ("lem:pulse", ``InheritanceMoments.pulseLikelihood_nonneg),
   ("lem:pulse", ``InheritanceMoments.pulseLikelihood_total),
   ("lem:pulse", ``InheritanceMoments.historyWeight_quadratic),
   ("lem:pulse", ``InheritanceMoments.continuous_historyWeight),
   ("lem:pulse", ``InheritanceMoments.historyAverage_eq),
   ("lem:pulse", ``InheritanceMoments.pulseAverage_eq),
   ("lem:pulse", ``InheritanceMoments.pulseAverage_eq_of_moments),
   ("lem:pulse", ``InheritanceMoments.oneAverage_eq),
   ("lem:pulse", ``InheritanceMoments.multilocus_equivalence),
   ("thm:quadrature", ``InheritanceMoments.second_zero_of_mean_zero),
   ("thm:quadrature", ``InheritanceMoments.second_pos_of_mean_ne_zero),
   ("thm:quadrature", ``InheritanceMoments.supportPoint_nonneg),
   ("thm:quadrature", ``InheritanceMoments.supportPoint_le_one),
   ("thm:quadrature", ``InheritanceMoments.supportWeight_nonneg),
   ("thm:quadrature", ``InheritanceMoments.supportWeight_le_one),
   ("thm:quadrature", ``InheritanceMoments.compressed_mean),
   ("thm:quadrature", ``InheritanceMoments.compressed_second),
   ("thm:quadrature", ``InheritanceMoments.twoPoint_moment),
   ("thm:quadrature", ``InheritanceMoments.project_support),
   ("thm:quadrature", ``InheritanceMoments.compressed_sameMoments),
   ("thm:quadrature", ``InheritanceMoments.two_atom_representation),
   ("thm:quadrature", ``InheritanceMoments.two_call_reduction),
   ("thm:quadrature", ``InheritanceMoments.zero_variance_single_call),
   ("thm:interior", ``InheritanceMoments.interior_bounds),
   ("thm:interior", ``InheritanceMoments.interior_moments),
   ("thm:interior", ``InheritanceMoments.twoNode_moment),
   ("thm:interior", ``InheritanceMoments.interior_two_call_reduction),
   ("thm:observations", ``InheritanceMoments.withinProbability_from_history),
   ("thm:observations", ``InheritanceMoments.crossProbability_from_route),
   ("thm:observations", ``InheritanceMoments.crossAverage_eq),
   ("thm:observations", ``InheritanceMoments.withinAverage_eq),
   ("thm:observations", ``InheritanceMoments.variance_effect),
   ("thm:observations", ``InheritanceMoments.variance_detectable),
   ("thm:observations", ``InheritanceMoments.recover_moments),
   ("thm:observations", ``InheritanceMoments.observables_iff_moments),
   ("lem:example", ``InheritanceMoments.examples_sameMoments),
   ("lem:example", ``InheritanceMoments.examples_distinct),
   ("lem:example", ``InheritanceMoments.example_atoms_interior),
   ("lem:example", ``InheritanceMoments.distinct_indistinguishable_laws),
   ("lem:response", ``InheritanceMoments.pair_contrast),
   ("lem:response", ``InheritanceMoments.response_eq),
   ("lem:lag", ``InheritanceMoments.wait_event),
   ("lem:lag", ``InheritanceMoments.lag_integrable),
   ("lem:lag", ``InheritanceMoments.lag_lower),
   ("lem:lag", ``InheritanceMoments.lag_upper),
   ("lem:positive", ``InheritanceMoments.contrast_positive),
   ("lem:positive", ``InheritanceMoments.response_positive),
   ("lem:top", ``InheritanceMoments.mixed_top),
   ("lem:top", ``InheritanceMoments.routing_top),
   ("lem:top", ``InheritanceMoments.score_top),
   ("thm:design", ``InheritanceMoments.design_iff)]

elab "#verify_inheritancemoments" : command => do
  let env ← getEnv
  let included : List Name := [`InheritanceMoments,
    `InheritanceMoments.AuxDefs,
    `InheritanceMoments.Beta,
    `InheritanceMoments.Bounds,
    `InheritanceMoments.Compression,
    `InheritanceMoments.Defs,
    `InheritanceMoments.Design,
    `InheritanceMoments.DesignDefs,
    `InheritanceMoments.Engine,
    `InheritanceMoments.EngineDefs,
    `InheritanceMoments.Epoch,
    `InheritanceMoments.EpochDefs,
    `InheritanceMoments.ExtendedDefs,
    `InheritanceMoments.Flags,
    `InheritanceMoments.Genealogy,
    `InheritanceMoments.Interior,
    `InheritanceMoments.Joint,
    `InheritanceMoments.LawDefs,
    `InheritanceMoments.Main,
    `InheritanceMoments.Mixture,
    `InheritanceMoments.MixtureDefs,
    `InheritanceMoments.Moments,
    `InheritanceMoments.Population,
    `InheritanceMoments.PopulationDefs,
    `InheritanceMoments.Profiles,
    `InheritanceMoments.Pulse,
    `InheritanceMoments.SiteDefs,
    `InheritanceMoments.Sites,
    `InheritanceMoments.Solution,
    `InheritanceMoments.Substitution,
    `InheritanceMoments.Tree,
    `InheritanceMoments.TreeDefs]
  let required : List Name := [`InheritanceMomentsChallenge.integrable_continuous,
    `InheritanceMomentsChallenge.moment_zero,
    `InheritanceMomentsChallenge.mixedMoment_zero_right,
    `InheritanceMomentsChallenge.mixedMoment_step,
    `InheritanceMomentsChallenge.mixedMoment_eq_of_sameMoments,
    `InheritanceMomentsChallenge.sameMoments_of_exact_mixed,
    `InheritanceMomentsChallenge.countMass_eq,
    `InheritanceMomentsChallenge.counts_iff_moments,
    `InheritanceMomentsChallenge.countProbability_nonneg,
    `InheritanceMomentsChallenge.countProbability_total,
    `InheritanceMomentsChallenge.countMass_nonneg,
    `InheritanceMomentsChallenge.countMass_total,
    `InheritanceMomentsChallenge.flag_size,
    `InheritanceMomentsChallenge.flag_probability,
    `InheritanceMomentsChallenge.flag_total,
    `InheritanceMomentsChallenge.flag_average,
    `InheritanceMomentsChallenge.routingAverage_eq,
    `InheritanceMomentsChallenge.routingAverage_eq_of_sameMoments,
    `InheritanceMomentsChallenge.genealogyAverage_eq,
    `InheritanceMomentsChallenge.genealogyAverage_eq_of_sameMoments,
    `InheritanceMomentsChallenge.monomial_nonneg,
    `InheritanceMomentsChallenge.monomial_add,
    `InheritanceMomentsChallenge.monomial_continuous,
    `InheritanceMomentsChallenge.monomial_integrable,
    `InheritanceMomentsChallenge.joint_nonneg,
    `InheritanceMomentsChallenge.joint_independent,
    `InheritanceMomentsChallenge.average_expansion,
    `InheritanceMomentsChallenge.product_expansion,
    `InheritanceMomentsChallenge.independent_equivalence,
    `InheritanceMomentsChallenge.beta_density,
    `InheritanceMomentsChallenge.beta_integral,
    `InheritanceMomentsChallenge.beta_shift,
    `InheritanceMomentsChallenge.beta_mixed,
    `InheritanceMomentsChallenge.beta_left,
    `InheritanceMomentsChallenge.beta_right,
    `InheritanceMomentsChallenge.beta_recurrence,
    `InheritanceMomentsChallenge.fixed_mixed,
    `InheritanceMomentsChallenge.mixture_probability,
    `InheritanceMomentsChallenge.mixture_moment,
    `InheritanceMomentsChallenge.sign_product,
    `InheritanceMomentsChallenge.character_product,
    `InheritanceMomentsChallenge.character_identity,
    `InheritanceMomentsChallenge.character_sum,
    `InheritanceMomentsChallenge.character_orthogonal,
    `InheritanceMomentsChallenge.substitution_split,
    `InheritanceMomentsChallenge.substitution_stochastic,
    `InheritanceMomentsChallenge.substitution_eigen,
    `InheritanceMomentsChallenge.active_subadditive,
    `InheritanceMomentsChallenge.block_product,
    `InheritanceMomentsChallenge.block_loss,
    `InheritanceMomentsChallenge.block_eigen,
    `InheritanceMomentsChallenge.uniform_root,
    `InheritanceMomentsChallenge.block_orthogonal,
    `InheritanceMomentsChallenge.inversion,
    `InheritanceMomentsChallenge.root_character,
    `InheritanceMomentsChallenge.forced_mode,
    `InheritanceMomentsChallenge.tree_eigen,
    `InheritanceMomentsChallenge.tree_character,
    `InheritanceMomentsChallenge.profile_sum,
    `InheritanceMomentsChallenge.profile_convolution,
    `InheritanceMomentsChallenge.one_merge_drop,
    `InheritanceMomentsChallenge.merger_loss,
    `InheritanceMomentsChallenge.wait_mode,
    `InheritanceMomentsChallenge.root_mode,
    `InheritanceMomentsChallenge.evaluate_append,
    `InheritanceMomentsChallenge.evaluate_cons,
    `InheritanceMomentsChallenge.evaluate_continuous,
    `InheritanceMomentsChallenge.evaluate_flat,
    `InheritanceMomentsChallenge.wait_add,
    `InheritanceMomentsChallenge.lift_modes,
    `InheritanceMomentsChallenge.spectral_bound,
    `InheritanceMomentsChallenge.spectrum_exact,
    `InheritanceMomentsChallenge.atom_product,
    `InheritanceMomentsChallenge.route_action,
    `InheritanceMomentsChallenge.read_merge,
    `InheritanceMomentsChallenge.read_waves,
    `InheritanceMomentsChallenge.time_action,
    `InheritanceMomentsChallenge.extend_value,
    `InheritanceMomentsChallenge.run_exact,
    `InheritanceMomentsChallenge.layer_expansion,
    `InheritanceMomentsChallenge.msci_average,
    `InheritanceMomentsChallenge.mixture_layers,
    `InheritanceMomentsChallenge.layers_continuous,
    `InheritanceMomentsChallenge.msci_dna,
    `InheritanceMomentsChallenge.folded_label,
    `InheritanceMomentsChallenge.grouped_label,
    `InheritanceMomentsChallenge.character_shift,
    `InheritanceMomentsChallenge.translate_character,
    `InheritanceMomentsChallenge.shift_involution,
    `InheritanceMomentsChallenge.substitution_increment,
    `InheritanceMomentsChallenge.transform_shift,
    `InheritanceMomentsChallenge.branch_transform,
    `InheritanceMomentsChallenge.ancestral_transform,
    `InheritanceMomentsChallenge.branch_at_mode,
    `InheritanceMomentsChallenge.transform_add,
    `InheritanceMomentsChallenge.transform_list,
    `InheritanceMomentsChallenge.transform_continuous_iff,
    `InheritanceMomentsChallenge.transform_interval,
    `InheritanceMomentsChallenge.transform_integral,
    `InheritanceMomentsChallenge.positive_root,
    `InheritanceMomentsChallenge.root_transform,
    `InheritanceMomentsChallenge.merger_continuous,
    `InheritanceMomentsChallenge.epoch_transform,
    `InheritanceMomentsChallenge.stage_transform,
    `InheritanceMomentsChallenge.population_transform,
    `InheritanceMomentsChallenge.msci_nucleotides,
    `InheritanceMomentsChallenge.posterior_total,
    `InheritanceMomentsChallenge.outside_eq,
    `InheritanceMomentsChallenge.posterior_moment,
    `InheritanceMomentsChallenge.taylor_enclosure,
    `InheritanceMomentsChallenge.outward_enclosure,
    `InheritanceMomentsChallenge.signed_enclosure,
    `InheritanceMomentsChallenge.product_enclosure,
    `InheritanceMomentsChallenge.double_enclosure,
    `InheritanceMomentsChallenge.quotient_enclosure,
    `InheritanceMomentsChallenge.sum_enclosure,
    `InheritanceMomentsChallenge.variance_enclosure,
    `InheritanceMomentsChallenge.integral_quadratic,
    `InheritanceMomentsChallenge.moment_nonneg,
    `InheritanceMomentsChallenge.mean_le_one,
    `InheritanceMomentsChallenge.second_le_mean,
    `InheritanceMomentsChallenge.variance_eq_integral,
    `InheritanceMomentsChallenge.variance_nonneg,
    `InheritanceMomentsChallenge.mean_sq_le_second,
    `InheritanceMomentsChallenge.sum_history,
    `InheritanceMomentsChallenge.historyWeight_total,
    `InheritanceMomentsChallenge.historyWeight_nonneg,
    `InheritanceMomentsChallenge.pulseLikelihood_nonneg,
    `InheritanceMomentsChallenge.pulseLikelihood_total,
    `InheritanceMomentsChallenge.historyWeight_quadratic,
    `InheritanceMomentsChallenge.continuous_historyWeight,
    `InheritanceMomentsChallenge.historyAverage_eq,
    `InheritanceMomentsChallenge.pulseAverage_eq,
    `InheritanceMomentsChallenge.pulseAverage_eq_of_moments,
    `InheritanceMomentsChallenge.oneAverage_eq,
    `InheritanceMomentsChallenge.multilocus_equivalence,
    `InheritanceMomentsChallenge.second_zero_of_mean_zero,
    `InheritanceMomentsChallenge.second_pos_of_mean_ne_zero,
    `InheritanceMomentsChallenge.supportPoint_nonneg,
    `InheritanceMomentsChallenge.supportPoint_le_one,
    `InheritanceMomentsChallenge.supportWeight_nonneg,
    `InheritanceMomentsChallenge.supportWeight_le_one,
    `InheritanceMomentsChallenge.compressed_mean,
    `InheritanceMomentsChallenge.compressed_second,
    `InheritanceMomentsChallenge.twoPoint_moment,
    `InheritanceMomentsChallenge.project_support,
    `InheritanceMomentsChallenge.compressed_sameMoments,
    `InheritanceMomentsChallenge.two_atom_representation,
    `InheritanceMomentsChallenge.two_call_reduction,
    `InheritanceMomentsChallenge.zero_variance_single_call,
    `InheritanceMomentsChallenge.interior_bounds,
    `InheritanceMomentsChallenge.interior_moments,
    `InheritanceMomentsChallenge.twoNode_moment,
    `InheritanceMomentsChallenge.interior_two_call_reduction,
    `InheritanceMomentsChallenge.withinProbability_from_history,
    `InheritanceMomentsChallenge.crossProbability_from_route,
    `InheritanceMomentsChallenge.crossAverage_eq,
    `InheritanceMomentsChallenge.withinAverage_eq,
    `InheritanceMomentsChallenge.variance_effect,
    `InheritanceMomentsChallenge.variance_detectable,
    `InheritanceMomentsChallenge.recover_moments,
    `InheritanceMomentsChallenge.observables_iff_moments,
    `InheritanceMomentsChallenge.examples_sameMoments,
    `InheritanceMomentsChallenge.examples_distinct,
    `InheritanceMomentsChallenge.example_atoms_interior,
    `InheritanceMomentsChallenge.distinct_indistinguishable_laws,
    `InheritanceMomentsChallenge.pair_contrast,
    `InheritanceMomentsChallenge.response_eq,
    `InheritanceMomentsChallenge.wait_event,
    `InheritanceMomentsChallenge.lag_integrable,
    `InheritanceMomentsChallenge.lag_lower,
    `InheritanceMomentsChallenge.lag_upper,
    `InheritanceMomentsChallenge.contrast_positive,
    `InheritanceMomentsChallenge.response_positive,
    `InheritanceMomentsChallenge.mixed_top,
    `InheritanceMomentsChallenge.routing_top,
    `InheritanceMomentsChallenge.score_top,
    `InheritanceMomentsChallenge.design_iff]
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

#verify_inheritancemoments
