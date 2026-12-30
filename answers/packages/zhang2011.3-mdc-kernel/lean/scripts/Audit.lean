module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all MdcKernel.Bellman
import all MdcKernel.Budget
import all MdcKernel.Defs
import all MdcKernel.Graft
import all MdcKernel.Main
import all MdcKernel.Shape
import all MdcKernel.Trees
import all MdcKernel.Solution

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
  [("lem:missing", ``MdcKernel.leaves_nonempty),
   ("lem:missing", ``MdcKernel.clade_subset),
   ("lem:missing", ``MdcKernel.clade_nonempty),
   ("lem:missing", ``MdcKernel.root_mem_clades),
   ("lem:missing", ``MdcKernel.disjoint_clades),
   ("lem:missing", ``MdcKernel.root_not_child_clades),
   ("lem:missing", ``MdcKernel.clades_card),
   ("lem:missing", ``MdcKernel.lineages_of_subset),
   ("lem:missing", ``MdcKernel.lineages_zero_iff),
   ("lem:missing", ``MdcKernel.lineages_pos),
   ("lem:missing", ``MdcKernel.lineages_one_clade),
   ("lem:missing", ``MdcKernel.missing_clade_cost),
   ("lem:missing", ``MdcKernel.missing_clades_le_dc),
   ("lem:missing", ``MdcKernel.lineages_clade),
   ("lem:missing", ``MdcKernel.dc_self),
   ("lem:missing", ``MdcKernel.dc_zero_iff_clades),
   ("thm:budget", ``MdcKernel.mem_common),
   ("thm:budget", ``MdcKernel.consensus_cover),
   ("thm:budget", ``MdcKernel.consensus_card_bound),
   ("thm:budget", ``MdcKernel.deficit_le_total),
   ("thm:budget", ``MdcKernel.total_congr_clades),
   ("thm:budget", ``MdcKernel.many_genes_input),
   ("thm:budget", ``MdcKernel.input_scan_iff),
   ("lem:graft", ``MdcKernel.factor_count_le_deficit),
   ("lem:graft", ``MdcKernel.reduced_taxa_le_three_deficit),
   ("lem:graft", ``MdcKernel.maximum_factor_size),
   ("thm:kernel", ``MdcKernel.kernel_size_bounds),
   ("lem:graft", ``MdcKernel.Shape.count_identity),
   ("lem:graft", ``MdcKernel.Shape.cluster_deficit_identity),
   ("lem:graft", ``MdcKernel.Shape.factor_taxa_bound),
   ("lem:graft", ``MdcKernel.Shape.factor_count_bound),
   ("lem:graft", ``MdcKernel.consensus_shape_deficit),
   ("thm:kernel", ``MdcKernel.consensus_kernel_size),
   ("lem:graft", ``MdcKernel.lineages_node_left),
   ("lem:graft", ``MdcKernel.lineages_node_right),
   ("lem:graft", ``MdcKernel.dc_species_node),
   ("lem:graft", ``MdcKernel.dc_graft),
   ("lem:graft", ``MdcKernel.total_graft),
   ("thm:kernel", ``MdcKernel.product_optimum),
   ("thm:kernel", ``MdcKernel.product_optimal_iff),
   ("thm:dp", ``MdcKernel.total_eq_treeWeight),
   ("thm:dp", ``MdcKernel.treeWeight_node),
   ("thm:dp", ``MdcKernel.bellman_lower_bound),
   ("thm:dp", ``MdcKernel.bellman_mdc_certificate),
   ("thm:dp", ``MdcKernel.split_assignment_count),
   ("lem:triple", ``MdcKernel.triplet_dc_table),
   ("lem:anchor", ``MdcKernel.restriction_spec),
   ("lem:anchor", ``MdcKernel.clade_laminar),
   ("lem:anchor", ``MdcKernel.mixed_budget),
   ("lem:anchor", ``MdcKernel.anchor_frontier),
   ("thm:anchor", ``MdcKernel.anchor_average),
   ("thm:anchor", ``MdcKernel.induced_join),
   ("lem:rep", ``MdcKernel.singleton_clade),
   ("lem:rep", ``MdcKernel.representative_exists),
   ("lem:rep", ``MdcKernel.representative_cost),
   ("thm:anchor", ``MdcKernel.multicopy_frontier),
   ("thm:anchor", ``MdcKernel.induced_leaf),
   ("thm:anchor", ``MdcKernel.profile_frontiers),
   ("thm:dp", ``MdcKernel.factor_power_sum)]

elab "#verify_results" : command => do
  let env ← getEnv
  let included : List Name := [`MdcKernel.Bellman,
    `MdcKernel.Budget,
    `MdcKernel.Defs,
    `MdcKernel.Graft,
    `MdcKernel.Main,
    `MdcKernel.Shape,
    `MdcKernel.Trees,
    `MdcKernel.Solution]
  let required : List Name := [`MdcKernelChallenge.leaves_nonempty,
    `MdcKernelChallenge.clade_subset,
    `MdcKernelChallenge.clade_nonempty,
    `MdcKernelChallenge.root_mem_clades,
    `MdcKernelChallenge.disjoint_clades,
    `MdcKernelChallenge.root_not_child_clades,
    `MdcKernelChallenge.clades_card,
    `MdcKernelChallenge.lineages_of_subset,
    `MdcKernelChallenge.lineages_zero_iff,
    `MdcKernelChallenge.lineages_pos,
    `MdcKernelChallenge.lineages_one_clade,
    `MdcKernelChallenge.missing_clade_cost,
    `MdcKernelChallenge.missing_clades_le_dc,
    `MdcKernelChallenge.lineages_clade,
    `MdcKernelChallenge.dc_self,
    `MdcKernelChallenge.dc_zero_iff_clades,
    `MdcKernelChallenge.mem_common,
    `MdcKernelChallenge.consensus_cover,
    `MdcKernelChallenge.consensus_card_bound,
    `MdcKernelChallenge.deficit_le_total,
    `MdcKernelChallenge.total_congr_clades,
    `MdcKernelChallenge.many_genes_input,
    `MdcKernelChallenge.input_scan_iff,
    `MdcKernelChallenge.factor_count_le_deficit,
    `MdcKernelChallenge.reduced_taxa_le_three_deficit,
    `MdcKernelChallenge.maximum_factor_size,
    `MdcKernelChallenge.kernel_size_bounds,
    `MdcKernelChallenge.Shape.count_identity,
    `MdcKernelChallenge.Shape.cluster_deficit_identity,
    `MdcKernelChallenge.Shape.factor_taxa_bound,
    `MdcKernelChallenge.Shape.factor_count_bound,
    `MdcKernelChallenge.consensus_shape_deficit,
    `MdcKernelChallenge.consensus_kernel_size,
    `MdcKernelChallenge.lineages_node_left,
    `MdcKernelChallenge.lineages_node_right,
    `MdcKernelChallenge.dc_species_node,
    `MdcKernelChallenge.dc_graft,
    `MdcKernelChallenge.total_graft,
    `MdcKernelChallenge.product_optimum,
    `MdcKernelChallenge.product_optimal_iff,
    `MdcKernelChallenge.total_eq_treeWeight,
    `MdcKernelChallenge.treeWeight_node,
    `MdcKernelChallenge.bellman_lower_bound,
    `MdcKernelChallenge.bellman_mdc_certificate,
    `MdcKernelChallenge.split_assignment_count,
    `MdcKernelChallenge.triplet_dc_table,
    `MdcKernelChallenge.restriction_spec,
    `MdcKernelChallenge.clade_laminar,
    `MdcKernelChallenge.mixed_budget,
    `MdcKernelChallenge.anchor_frontier,
    `MdcKernelChallenge.anchor_average,
    `MdcKernelChallenge.induced_join,
    `MdcKernelChallenge.singleton_clade,
    `MdcKernelChallenge.representative_exists,
    `MdcKernelChallenge.representative_cost,
    `MdcKernelChallenge.multicopy_frontier,
    `MdcKernelChallenge.induced_leaf,
    `MdcKernelChallenge.profile_frontiers,
    `MdcKernelChallenge.factor_power_sum]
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

#verify_results
