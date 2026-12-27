module
public meta import Lean.Elab.Command
import all LinkedTerraces.Defs
import all LinkedTerraces.Algebra
import all LinkedTerraces.Cones
import all LinkedTerraces.Trees
import all LinkedTerraces.MSC
import all LinkedTerraces.Anchors
import all LinkedTerraces.Examples
import all LinkedTerraces.Solution

open Lean Elab Command
namespace TerraceAudit
meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
meta def selected : List Name := [
  ``LinkedTerraces.binary_nonnegative,
  ``LinkedTerracesChallenge.binary_nonnegative,
  ``LinkedTerraces.mulVec_nonnegative,
  ``LinkedTerracesChallenge.mulVec_nonnegative,
  ``LinkedTerraces.small_step_positive,
  ``LinkedTerracesChallenge.small_step_positive,
  ``LinkedTerraces.positive_transport,
  ``LinkedTerracesChallenge.positive_transport,
  ``LinkedTerraces.certificate_positive_images,
  ``LinkedTerracesChallenge.certificate_positive_images,
  ``LinkedTerraces.certificate_cones,
  ``LinkedTerracesChallenge.certificate_cones,
  ``LinkedTerraces.column_in_cone,
  ``LinkedTerracesChallenge.column_in_cone,
  ``LinkedTerraces.columns_factorization,
  ``LinkedTerracesChallenge.columns_factorization,
  ``LinkedTerraces.cones_certificate,
  ``LinkedTerracesChallenge.cones_certificate,
  ``LinkedTerraces.cones_iff_certificate,
  ``LinkedTerracesChallenge.cones_iff_certificate,
  ``LinkedTerraces.zero_invisible_preserves,
  ``LinkedTerracesChallenge.zero_invisible_preserves,
  ``LinkedTerraces.zero_invisible_bounds,
  ``LinkedTerracesChallenge.zero_invisible_bounds,
  ``LinkedTerraces.continuous_mulVec,
  ``LinkedTerracesChallenge.continuous_mulVec,
  ``LinkedTerraces.bounded_observation,
  ``LinkedTerracesChallenge.bounded_observation,
  ``LinkedTerraces.positive_inclusion_columns,
  ``LinkedTerracesChallenge.positive_inclusion_columns,
  ``LinkedTerraces.positive_images_iff_certificate,
  ``LinkedTerracesChallenge.positive_images_iff_certificate,
  ``LinkedTerraces.positive_images_iff_cones,
  ``LinkedTerracesChallenge.positive_images_iff_cones,
  ``LinkedTerraces.exists_mrca,
  ``LinkedTerracesChallenge.exists_mrca,
  ``LinkedTerraces.mrca_spec,
  ``LinkedTerracesChallenge.mrca_spec,
  ``LinkedTerraces.mrca_unique,
  ``LinkedTerracesChallenge.mrca_unique,
  ``LinkedTerraces.separates_iff_path,
  ``LinkedTerracesChallenge.separates_iff_path,
  ``LinkedTerraces.tree_path_incidence,
  ``LinkedTerracesChallenge.tree_path_incidence,
  ``LinkedTerraces.tree_incidence_binary,
  ``LinkedTerracesChallenge.tree_incidence_binary,
  ``LinkedTerraces.separating_clade_is_edge,
  ``LinkedTerracesChallenge.separating_clade_is_edge,
  ``LinkedTerraces.resolved_row_visible,
  ``LinkedTerracesChallenge.resolved_row_visible,
  ``LinkedTerraces.anchor_pair_clade,
  ``LinkedTerracesChallenge.anchor_pair_clade,
  ``LinkedTerraces.anchor_ancestors_chain,
  ``LinkedTerracesChallenge.anchor_ancestors_chain,
  ``LinkedTerraces.msc_history_formula,
  ``LinkedTerracesChallenge.msc_history_formula,
  ``LinkedTerraces.msc_probability_positive,
  ``LinkedTerracesChallenge.msc_probability_positive,
  ``LinkedTerraces.msc_probability_sum,
  ``LinkedTerracesChallenge.msc_probability_sum,
  ``LinkedTerraces.msc_probability_le_one,
  ``LinkedTerracesChallenge.msc_probability_le_one,
  ``LinkedTerraces.likelihood_bounds,
  ``LinkedTerracesChallenge.likelihood_bounds,
  ``LinkedTerraces.visible_positive_length,
  ``LinkedTerracesChallenge.visible_positive_length,
  ``LinkedTerraces.positive_image_lengths,
  ``LinkedTerracesChallenge.positive_image_lengths,
  ``LinkedTerraces.msc_concordant_gt,
  ``LinkedTerracesChallenge.msc_concordant_gt,
  ``LinkedTerraces.msc_discordant_lt,
  ``LinkedTerracesChallenge.msc_discordant_lt,
  ``LinkedTerraces.msc_length_injective,
  ``LinkedTerracesChallenge.msc_length_injective,
  ``LinkedTerraces.msc_law_injective,
  ``LinkedTerracesChallenge.msc_law_injective,
  ``LinkedTerraces.law_vector_injective,
  ``LinkedTerracesChallenge.law_vector_injective,
  ``LinkedTerraces.fixed_labels_family_iff,
  ``LinkedTerracesChallenge.fixed_labels_family_iff,
  ``LinkedTerraces.equal_families_labels,
  ``LinkedTerracesChallenge.equal_families_labels,
  ``LinkedTerraces.probability_families_iff,
  ``LinkedTerracesChallenge.probability_families_iff,
  ``LinkedTerraces.probability_families_iff_certificate,
  ``LinkedTerracesChallenge.probability_families_iff_certificate,
  ``LinkedTerraces.likelihood_values_equal,
  ``LinkedTerracesChallenge.likelihood_values_equal,
  ``LinkedTerraces.profiles_equal,
  ``LinkedTerracesChallenge.profiles_equal,
  ``LinkedTerraces.likelihood_attainment_equal,
  ``LinkedTerracesChallenge.likelihood_attainment_equal,
  ``LinkedTerraces.richer_law_families_iff,
  ``LinkedTerracesChallenge.richer_law_families_iff,
  ``LinkedTerraces.mem_row_support,
  ``LinkedTerracesChallenge.mem_row_support,
  ``LinkedTerraces.mem_column_support,
  ``LinkedTerracesChallenge.mem_column_support,
  ``LinkedTerraces.mem_principal_upper,
  ``LinkedTerracesChallenge.mem_principal_upper,
  ``LinkedTerraces.nested_columns_rows_total,
  ``LinkedTerracesChallenge.nested_columns_rows_total,
  ``LinkedTerraces.column_is_principal,
  ``LinkedTerracesChallenge.column_is_principal,
  ``LinkedTerraces.principal_is_column,
  ``LinkedTerracesChallenge.principal_is_column,
  ``LinkedTerraces.binary_column_eq_of_support,
  ``LinkedTerracesChallenge.binary_column_eq_of_support,
  ``LinkedTerraces.equal_row_order_cones,
  ``LinkedTerracesChallenge.equal_row_order_cones,
  ``LinkedTerraces.row_subset_coordinates,
  ``LinkedTerracesChallenge.row_subset_coordinates,
  ``LinkedTerraces.row_strict_coordinates,
  ``LinkedTerracesChallenge.row_strict_coordinates,
  ``LinkedTerraces.nested_coordinate_order,
  ``LinkedTerracesChallenge.nested_coordinate_order,
  ``LinkedTerraces.nested_images_iff_order,
  ``LinkedTerracesChallenge.nested_images_iff_order,
  ``LinkedTerraces.nested_common_point_equal,
  ``LinkedTerracesChallenge.nested_common_point_equal,
  ``LinkedTerraces.nested_images_equal_or_disjoint,
  ``LinkedTerracesChallenge.nested_images_equal_or_disjoint,
  ``LinkedTerraces.anchor_incidence_nested,
  ``LinkedTerracesChallenge.anchor_incidence_nested,
  ``LinkedTerraces.anchor_families_iff_order,
  ``LinkedTerracesChallenge.anchor_families_iff_order,
  ``LinkedTerraces.two_row_likelihood,
  ``LinkedTerracesChallenge.two_row_likelihood,
  ``LinkedTerraces.balanced_fixture_coordinates,
  ``LinkedTerracesChallenge.balanced_fixture_coordinates,
  ``LinkedTerraces.ordered_fixture_coordinates,
  ``LinkedTerracesChallenge.ordered_fixture_coordinates,
  ``LinkedTerraces.balanced_fixture_bound,
  ``LinkedTerracesChallenge.balanced_fixture_bound,
  ``LinkedTerraces.ordered_lengths_positive,
  ``LinkedTerracesChallenge.ordered_lengths_positive,
  ``LinkedTerraces.ordered_fixture_likelihood,
  ``LinkedTerracesChallenge.ordered_fixture_likelihood,
  ``LinkedTerraces.four_taxon_score_separation,
  ``LinkedTerracesChallenge.four_taxon_score_separation,
  ``LinkedTerraces.four_taxon_profile_separation,
  ``LinkedTerracesChallenge.four_taxon_profile_separation
]
elab "#auditTerraces" : command => do
  let env ← getEnv
  let mut checked : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`LinkedTerraces).isPrefixOf m && m != `LinkedTerraces.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        unless axs.all (allowed.contains ·) do
          throwError m!"Forbidden axiom dependency for {c}: {axs}"
        checked := checked.insert c
  for n in selected do
    let axs ← liftCoreM <| collectAxioms n
    unless axs.all (allowed.contains ·) do
      throwError m!"Forbidden axiom dependency for {n}: {axs}"
    let names := ", ".intercalate (axs.toList.map toString)
    logInfo s!"'{n}' depends on axioms: [{names}]"
  logInfo s!"Enforced axiom allowlist for {checked.size} library declarations and {selected.length} selected targets."
end TerraceAudit
#auditTerraces
