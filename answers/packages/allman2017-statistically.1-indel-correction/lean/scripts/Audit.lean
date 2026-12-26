module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all IndelMoments.Channel
import all IndelMoments.Defs
import all IndelMoments.Fourier
import all IndelMoments.LeafRecovery
import all IndelMoments.LengthVariance
import all IndelMoments.Main
import all IndelMoments.Recovery
import all IndelMoments.StarRecovery
import all IndelMoments.TreeChannel
import all IndelMoments.TreeFork
import all IndelMoments.TreeIndelQuotient
import all IndelMoments.TreeLaw
import all IndelMoments.TreeLexTopologyObserved
import all IndelMoments.TreeMarginal
import all IndelMoments.TreeNormalizedMetric
import all IndelMoments.TreeObservedRecovery
import all IndelMoments.TreeRecovery
import all IndelMoments.TreeTopology
import all IndelMoments.TreeTopologyObserved
import all IndelMoments.TreeUniform
import all IndelMoments.TwoLeaf
import all IndelMoments.Solution

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("lem:bridge", ``IndelMoments.two_leaf_window_moment),
   ("lem:gap", ``IndelMoments.adjacent_originals_gap_iff),
   ("lem:gap", ``IndelMoments.history_adjacent_gap),
   ("thm:leafmoments", ``IndelMoments.two_leaf_exact_one),
   ("thm:leafmoments", ``IndelMoments.two_leaf_exact_two),
   ("thm:leafmoments", ``IndelMoments.exact_length_moment),
   ("thm:leafmoments", ``IndelMoments.exact_length_variance),
   ("thm:fiber", ``IndelMoments.leaf_observation_equivalence),
   ("thm:fiber", ``IndelMoments.nonboundary_label_classification),
   ("prop:collision", ``IndelMoments.two_leaf_observational_collision),
   ("thm:ancestor", ``IndelMoments.recovered_parameters),
   ("thm:ancestor", ``IndelMoments.feasible_iff_exists),
   ("thm:star", ``IndelMoments.three_leaf_star_identifiable),
   ("lem:tree-channel", ``IndelMoments.Tree.channel_mean_length),
   ("lem:tree-channel", ``IndelMoments.Tree.channel_mean_sign),
   ("lem:tree-channel", ``IndelMoments.Tree.channel_mean_pair),
   ("lem:tree-channel", ``IndelMoments.Tree.channel_mean_mixed),
   ("lem:tree-channel", ``IndelMoments.Tree.channel_mean_length_sq),
   ("lem:tree-channel", ``IndelMoments.Tree.uniform_channel),
   ("lem:tree-channel", ``IndelMoments.Tree.uniform_along),
   ("prop:tree-fork", ``IndelMoments.Tree.tree_pair_random_root),
   ("prop:tree-fork", ``IndelMoments.Tree.tree_observed_fork_moment),
   ("prop:tree-fork", ``IndelMoments.Tree.fork_sign_moment),
   ("prop:tree-fork", ``IndelMoments.Tree.fork_pair_moment),
   ("prop:tree-fork", ``IndelMoments.Tree.fork_length_moment),
   ("prop:tree-fork", ``IndelMoments.Tree.fork_mixed_moment),
   ("thm:tree-inverse", ``IndelMoments.Tree.fork_relative_variance_recovered),
   ("thm:tree-inverse", ``IndelMoments.Tree.fork_ancestral_mean_recovered),
   ("thm:tree-inverse", ``IndelMoments.Tree.fork_intercept_recovered),
   ("thm:tree-inverse", ``IndelMoments.Tree.normalized_variance_increment),
   ("thm:tree-inverse", ``IndelMoments.Tree.node_variance_step),
   ("lem:tree-lex", ``IndelMoments.Tree.zero_offspringVariance_iff),
   ("lem:tree-lex", ``IndelMoments.Tree.nodeLabel_step_eq_iff),
   ("lem:tree-lex", ``IndelMoments.Tree.nodeLabel_step_lt_iff),
   ("lem:tree-lex", ``IndelMoments.Tree.nodeLabel_extension_eq_iff),
   ("thm:tree-topology", ``IndelMoments.TreeTopology.recoverHierarchy_exact),
   ("thm:tree-topology", ``IndelMoments.Tree.recover_quotient_from_actual_tree),
   ("thm:tree-topology", ``IndelMoments.Tree.quotient_root_label_is_min),
   ("prop:tree-edges", ``IndelMoments.Tree.observed_quotient_edge_survival),
   ("prop:tree-edges", ``IndelMoments.Tree.observed_quotient_edge_insertion),
   ("prop:tree-edges", ``IndelMoments.Tree.observed_pendant_survival),
   ("prop:tree-edges", ``IndelMoments.Tree.observed_pendant_insertion),
   ("prop:tree-metric", ``IndelMoments.Tree.erasePure_profiles),
   ("prop:tree-metric", ``IndelMoments.Tree.actual_tree_quotient_substitution_distance),
   ("prop:tree-normalized", ``IndelMoments.Tree.actual_tree_normalized_sign_factorization),
   ("prop:tree-normalized", ``IndelMoments.Tree.edgeNormalizedCorrelation_eq_one_iff),
   ("prop:tree-normalized", ``IndelMoments.Tree.pendant_correlation_square),
   ("prop:tree-normalized", ``IndelMoments.Tree.internal_correlation_square),
   ("prop:tree-normalized", ``IndelMoments.Tree.binary_root_product_gauge)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/IndelMoments/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``IndelMomentsChallenge.walsh_orthogonality,
   ``IndelMomentsChallenge.window_cross_moment,
   ``IndelMomentsChallenge.conditional_cross_moment,
   ``IndelMomentsChallenge.count_contrast_eq,
   ``IndelMomentsChallenge.weighted_count_contrast_eq,
   ``IndelMomentsChallenge.one_profile_count_identity,
   ``IndelMomentsChallenge.two_profile_count_identity,
   ``IndelMomentsChallenge.adjacent_originals_iff,
   ``IndelMomentsChallenge.conditional_one_moment,
   ``IndelMomentsChallenge.conditional_two_moment,
   ``IndelMomentsChallenge.exact_one_moment,
   ``IndelMomentsChallenge.exact_two_moment,
   ``IndelMomentsChallenge.exact_length_moment,
   ``IndelMomentsChallenge.recovered_parameters,
   ``IndelMomentsChallenge.moment_map_injective,
   ``IndelMomentsChallenge.moments_feasible,
   ``IndelMomentsChallenge.feasible_recovery,
   ``IndelMomentsChallenge.feasible_iff_exists,
   ``IndelMomentsChallenge.two_leaf_window_moment,
   ``IndelMomentsChallenge.two_leaf_conditional_cross_moment,
   ``IndelMomentsChallenge.two_leaf_conditional_two,
   ``IndelMomentsChallenge.adjacent_originals_gap_iff,
   ``IndelMomentsChallenge.history_adjacent_gap,
   ``IndelMomentsChallenge.two_leaf_exact_one,
   ``IndelMomentsChallenge.two_leaf_exact_two,
   ``IndelMomentsChallenge.gap_polynomial_positive,
   ``IndelMomentsChallenge.positive_triple_products_injective,
   ``IndelMomentsChallenge.exact_length_second_moment,
   ``IndelMomentsChallenge.exact_length_variance,
   ``IndelMomentsChallenge.length_moments_unordered_iff,
   ``IndelMomentsChallenge.length_observations_unordered_iff,
   ``IndelMomentsChallenge.shared_gap_determined,
   ``IndelMomentsChallenge.leaf_observation_invariants,
   ``IndelMomentsChallenge.leaf_observation_equivalence,
   ``IndelMomentsChallenge.nonboundary_label_classification,
   ``IndelMomentsChallenge.correlation_product_recovered,
   ``IndelMomentsChallenge.positive_correlation_factorization,
   ``IndelMomentsChallenge.two_leaf_observational_collision,
   ``IndelMomentsChallenge.three_leaf_star_identifiable,
   ``IndelMomentsChallenge.mean_bind,
   ``IndelMomentsChallenge.mean_mapped,
   ``IndelMomentsChallenge.bind_valid,
   ``IndelMomentsChallenge.channel_valid,
   ``IndelMomentsChallenge.uniform_valid,
   ``IndelMomentsChallenge.along_valid,
   ``IndelMomentsChallenge.channel_mean_length,
   ``IndelMomentsChallenge.channel_mean_sign,
   ``IndelMomentsChallenge.channel_mean_pair,
   ``IndelMomentsChallenge.channel_mean_mixed,
   ``IndelMomentsChallenge.channel_mean_length_sq,
   ``IndelMomentsChallenge.pathGrowth_append,
   ``IndelMomentsChallenge.pathAttenuation_append,
   ``IndelMomentsChallenge.pathIntercept_append,
   ``IndelMomentsChallenge.along_mean_length,
   ``IndelMomentsChallenge.along_mean_sign,
   ``IndelMomentsChallenge.along_mean_pair,
   ``IndelMomentsChallenge.along_mean_mixed,
   ``IndelMomentsChallenge.uniform_site,
   ``IndelMomentsChallenge.uniform_channel,
   ``IndelMomentsChallenge.uniform_along,
   ``IndelMomentsChallenge.uniform_mean_sign_sq,
   ``IndelMomentsChallenge.uniform_mean_sign_fourth,
   ``IndelMomentsChallenge.uniform_mean_pair_sq,
   ``IndelMomentsChallenge.generate_valid,
   ``IndelMomentsChallenge.tip_marginal,
   ``IndelMomentsChallenge.fork_association,
   ``IndelMomentsChallenge.context_marginal,
   ``IndelMomentsChallenge.tree_pair_marginal,
   ``IndelMomentsChallenge.tree_pair_random_root,
   ``IndelMomentsChallenge.random_tree_valid,
   ``IndelMomentsChallenge.fork_factorization,
   ``IndelMomentsChallenge.fork_sign_moment,
   ``IndelMomentsChallenge.fork_pair_moment,
   ``IndelMomentsChallenge.fork_length_moment,
   ``IndelMomentsChallenge.fork_mixed_moment,
   ``IndelMomentsChallenge.fork_left_length,
   ``IndelMomentsChallenge.fork_right_length,
   ``IndelMomentsChallenge.tree_observed_fork_moment,
   ``IndelMomentsChallenge.node_mean_formula,
   ``IndelMomentsChallenge.node_mean_step,
   ``IndelMomentsChallenge.node_second_step,
   ``IndelMomentsChallenge.node_variance_step,
   ``IndelMomentsChallenge.exists_pairAncestor,
   ``IndelMomentsChallenge.pairAncestor_spec,
   ``IndelMomentsChallenge.cluster_pair_witness,
   ``IndelMomentsChallenge.thresholdCluster_eq,
   ``IndelMomentsChallenge.recoverHierarchy_exact,
   ``IndelMomentsChallenge.hierarchy_identified,
   ``IndelMomentsChallenge.root_height_is_min,
   ``IndelMomentsChallenge.same_root_branch_iff,
   ``IndelMomentsChallenge.root_branch_equivalence,
   ``IndelMomentsChallenge.normalized_length_covariance_inverse,
   ``IndelMomentsChallenge.ancestral_mean_inverse,
   ``IndelMomentsChallenge.path_intercept_inverse,
   ``IndelMomentsChallenge.pendant_survival_inverse,
   ``IndelMomentsChallenge.internal_survival_inverse,
   ``IndelMomentsChallenge.edge_insertion_inverse,
   ``IndelMomentsChallenge.normalized_variance_increment,
   ``IndelMomentsChallenge.normalized_variance_strict,
   ``IndelMomentsChallenge.recovered_substitution_product,
   ``IndelMomentsChallenge.corrected_substitution_square,
   ``IndelMomentsChallenge.attenuation_distance_product,
   ``IndelMomentsChallenge.pendant_correlation_square,
   ``IndelMomentsChallenge.internal_correlation_square,
   ``IndelMomentsChallenge.positive_correlation_square_injective,
   ``IndelMomentsChallenge.binary_root_product_gauge,
   ``IndelMomentsChallenge.fork_relative_variance_recovered,
   ``IndelMomentsChallenge.fork_ancestral_mean_recovered,
   ``IndelMomentsChallenge.fork_intercept_recovered,
   ``IndelMomentsChallenge.root_length_recovered,
   ``IndelMomentsChallenge.node_relative_variance_strict,
   ``IndelMomentsChallenge.observed_pendant_survival,
   ``IndelMomentsChallenge.observed_pendant_insertion,
   ``IndelMomentsChallenge.observed_internal_survival,
   ``IndelMomentsChallenge.observed_internal_insertion,
   ``IndelMomentsChallenge.observed_internal_insertion_from_recovered_survival,
   ``IndelMomentsChallenge.observed_pure_correlation,
   ``IndelMomentsChallenge.path_substitution_distance,
   ``IndelMomentsChallenge.observed_substitution_distance,
   ``IndelMomentsChallenge.observed_tree_ancestor_mean,
   ``IndelMomentsChallenge.observed_tree_substitution_distance,
   ``IndelMomentsChallenge.observed_tree_relative_variance,
   ``IndelMomentsChallenge.observed_tree_path_intercept,
   ``IndelMomentsChallenge.node_relative_variance_strict_extension,
   ``IndelMomentsChallenge.tipValue_liftRoute,
   ``IndelMomentsChallenge.placed_pair_moment,
   ``IndelMomentsChallenge.placed_relative_variance,
   ``IndelMomentsChallenge.routeMoment_swap,
   ``IndelMomentsChallenge.routeRelativeVariance_symmetric,
   ``IndelMomentsChallenge.placed_heights_strict,
   ``IndelMomentsChallenge.observed_covariance_is_cophenetic,
   ``IndelMomentsChallenge.recoverHierarchy_from_actual_tree,
   ``IndelMomentsChallenge.offspringVariance_nonneg,
   ``IndelMomentsChallenge.zero_offspringVariance_iff,
   ``IndelMomentsChallenge.pure_coefficients,
   ``IndelMomentsChallenge.pure_path_coefficients,
   ``IndelMomentsChallenge.node_pure_step,
   ``IndelMomentsChallenge.node_pure_extension,
   ``IndelMomentsChallenge.nodeLabel_pure_step,
   ``IndelMomentsChallenge.nodeLabel_step_lt_of_not_pure,
   ``IndelMomentsChallenge.nodeLabel_step_le,
   ``IndelMomentsChallenge.nodeLabel_step_eq_iff,
   ``IndelMomentsChallenge.nodeLabel_step_lt_iff,
   ``IndelMomentsChallenge.nodeLabel_extension_le,
   ``IndelMomentsChallenge.nodeLabel_extension_lt,
   ``IndelMomentsChallenge.nodeLabel_extension_eq_iff,
   ``IndelMomentsChallenge.pathSurvival_append,
   ``IndelMomentsChallenge.pure_prefix_intercept,
   ``IndelMomentsChallenge.pure_suffix_intercept,
   ``IndelMomentsChallenge.pure_component_observed_label,
   ``IndelMomentsChallenge.pure_component_observed_intercept,
   ``IndelMomentsChallenge.single_active_profiles,
   ``IndelMomentsChallenge.node_mean_append_path,
   ``IndelMomentsChallenge.observed_quotient_edge_survival,
   ``IndelMomentsChallenge.observed_quotient_edge_insertion,
   ``IndelMomentsChallenge.erasePure_cons,
   ``IndelMomentsChallenge.erasePure_profiles,
   ``IndelMomentsChallenge.quotient_pure_correlation_recovered,
   ``IndelMomentsChallenge.quotient_substitution_distance_recovered,
   ``IndelMomentsChallenge.actual_tree_quotient_substitution_distance,
   ``IndelMomentsChallenge.placed_ancestor_mean,
   ``IndelMomentsChallenge.placed_lex_label,
   ``IndelMomentsChallenge.routeAncestorMean_symmetric,
   ``IndelMomentsChallenge.routeLexLabel_symmetric,
   ``IndelMomentsChallenge.quotient_placed_lex_label,
   ``IndelMomentsChallenge.placed_lex_heights_strict,
   ``IndelMomentsChallenge.observed_lex_is_cophenetic,
   ``IndelMomentsChallenge.recover_quotient_from_actual_tree,
   ``IndelMomentsChallenge.nodeLabel_root,
   ``IndelMomentsChallenge.quotient_root_label_is_min,
   ``IndelMomentsChallenge.edgeNormalizedCorrelation_pos,
   ``IndelMomentsChallenge.edgeNormalizedCorrelation_le_one,
   ``IndelMomentsChallenge.edgeNormalizedCorrelation_eq_one_iff,
   ``IndelMomentsChallenge.pathNormalizedCorrelation_formula,
   ``IndelMomentsChallenge.pathNormalizedCorrelation_pos,
   ``IndelMomentsChallenge.pathNormalizedCorrelation_le_one,
   ``IndelMomentsChallenge.normalized_sign_factorization,
   ``IndelMomentsChallenge.actual_tree_normalized_sign_factorization]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `IndelMoments` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`IndelMoments).isPrefixOf m && m != `IndelMoments.Challenge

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

/-- The numbered results that the proof of `root` uses: those reached from it through constants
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

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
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
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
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
