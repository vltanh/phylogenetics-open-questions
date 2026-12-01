import Lean
import TreeChildDCHardness.Main
import TreeChildDCHardness.Solution

-- Enforcing transitive audit of every library and Solution declaration.
#print axioms TreeChildDCHardness.network_binary_tree_child
#print axioms TreeChildDCHardness.root_reaches
#print axioms TreeChildDCHardness.network_acyclic
#print axioms TreeChildDCHardness.temporal_on_arc
#print axioms TreeChildDCHardness.normal_parent_condition
#print axioms TreeChildDCHardness.arc_not_shortcut
#print axioms TreeChildDCHardness.all_leaves_contemporaneous
#print axioms TreeChildDCHardness.reticulation_count
#print axioms TreeChildDCHardness.local_display
#print axioms TreeChildDCHardness.local_display_unique
#print axioms TreeChildDCHardness.leafPath_realized
#print axioms TreeChildDCHardness.displayed_tree_unique_labels
#print axioms TreeChildDCHardness.leaf_depth_identity
#print axioms TreeChildDCHardness.exact_cost_identity
#print axioms TreeChildDCHardness.delta_bound
#print axioms TreeChildDCHardness.lca_sum_bounds
#print axioms TreeChildDCHardness.threshold_gap
#print axioms TreeChildDCHardness.switching_threshold_iff
#print axioms TreeChildDCHardness.reduction_iff
#print axioms TreeChildDCHardness.every_species_in_gene
#print axioms TreeChildDCHardness.polynomial_output_counts
#print axioms TreeChildDCHardness.nonnegative_threshold
#print axioms TreeChildDCHardness.taxa_card
#print axioms TreeChildDCHardness.vertices_card
#print axioms TreeChildDCHardness.gene_edges_count
#print axioms TreeChildDCHardness.coloring_lift_surjective

open Lean Elab Command

elab "#auditTreeChildDCHardness" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`TreeChildDCHardness).isPrefixOf moduleName && moduleName != `TreeChildDCHardness.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditTreeChildDCHardness
