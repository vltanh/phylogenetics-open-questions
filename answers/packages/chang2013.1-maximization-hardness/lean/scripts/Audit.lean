module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all TripletMax.Branches
import all TripletMax.CladeDefs
import all TripletMax.Clades
import all TripletMax.Comb
import all TripletMax.CombDefs
import all TripletMax.Common
import all TripletMax.CostDefs
import all TripletMax.Costs
import all TripletMax.CutDefs
import all TripletMax.CutPrice
import all TripletMax.Cuts
import all TripletMax.Defs
import all TripletMax.DupFull
import all TripletMax.Fill
import all TripletMax.FullDefs
import all TripletMax.Guard
import all TripletMax.Main
import all TripletMax.Minus
import all TripletMax.Optimal
import all TripletMax.Order
import all TripletMax.PathDefs
import all TripletMax.Paths
import all TripletMax.Sparse
import all TripletMax.SparseDefs
import all TripletMax.TreeBridge
import all TripletMax.Triples
import all TripletMax.Solution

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
  [("lca_nontrivial_ne_leaf", ``TripletMax.lca_nontrivial_ne_leaf),
   ("lca_trichotomy", ``TripletMax.lca_trichotomy),
   ("depth_count", ``TripletMax.depth_count),
   ("separated_iff", ``TripletMax.separated_iff),
   ("reconciliation_identity", ``TripletMax.reconciliation_identity),
   ("rf_family", ``TripletMax.rf_family),
   ("dup_eq_mismatch", ``TripletMax.dup_eq_mismatch),
   ("tinyRF_eq", ``TripletMax.tinyRF_eq),
   ("rf_eq_twice_dup", ``TripletMax.rf_eq_twice_dup),
   ("pruned_triplet", ``TripletMax.pruned_triplet),
   ("local_table", ``TripletMax.local_table),
   ("complement_length", ``TripletMax.complement_length),
   ("complement_usedTaxa", ``TripletMax.complement_usedTaxa),
   ("complement_taxa_predicate", ``TripletMax.complement_taxa_predicate),
   ("common_taxon_preserved", ``TripletMax.common_taxon_preserved),
   ("complement_block_count", ``TripletMax.complement_block_count),
   ("complement_dup_score", ``TripletMax.complement_dup_score),
   ("complement_rf_score", ``TripletMax.complement_rf_score),
   ("genes_union", ``TripletMax.genes_union),
   ("direct_dup", ``TripletMax.direct_dup),
   ("minus_score", ``TripletMax.minus_score),
   ("dup_decision_reduction", ``TripletMax.dup_decision_reduction),
   ("rf_decision_reduction", ``TripletMax.rf_decision_reduction),
   ("restricted_dup_decision_reduction", ``TripletMax.restricted_dup_decision_reduction),
   ("restricted_rf_decision_reduction", ``TripletMax.restricted_rf_decision_reduction),
   ("minus_decision", ``TripletMax.minus_decision),
   ("dup_order_iff", ``TripletMax.dup_order_iff),
   ("exact_dup_gap", ``TripletMax.exact_dup_gap),
   ("combined_score", ``TripletMax.combined_score),
   ("combined_order_iff", ``TripletMax.combined_order_iff),
   ("mixed_minus", ``TripletMax.mixed_minus),
   ("l_reduction_bounds_general", ``TripletMax.l_reduction_bounds_general),
   ("approximation_transfer_general", ``TripletMax.approximation_transfer_general),
   ("l_reduction_bounds", ``TripletMax.l_reduction_bounds),
   ("approximation_transfer", ``TripletMax.approximation_transfer),
   ("minus_scaled", ``TripletMax.minus_scaled),
   ("minus_gap", ``TripletMax.minus_gap),
   ("affine_error", ``TripletMax.affine_error),
   ("cut_identity", ``TripletMax.cut_identity),
   ("input_union", ``TripletMax.input_union),
   ("cut_threshold", ``TripletMax.cut_threshold),
   ("complete_coal", ``TripletMax.complete_coal),
   ("branch_bound", ``TripletMax.branch_bound),
   ("branch_equal", ``TripletMax.branch_equal),
   ("pair_bound", ``TripletMax.pair_bound),
   ("pair_equal", ``TripletMax.pair_equal),
   ("duplicate_combs", ``TripletMax.duplicate_combs),
   ("complete_dup_decision", ``TripletMax.complete_dup_decision),
   ("depth_order", ``TripletMax.depth_order),
   ("optimal_comb", ``TripletMax.optimal_comb),
   ("order_exists", ``TripletMax.order_exists),
   ("anchored_half", ``TripletMax.anchored_half),
   ("require_order", ``TripletMax.require_order),
   ("fixed_profile", ``TripletMax.fixed_profile),
   ("guarded_combs", ``TripletMax.guarded_combs),
   ("complete_decision", ``TripletMax.complete_decision),
   ("comb_decision", ``TripletMax.comb_decision),
   ("full_rf_price", ``TripletMax.full_rf_price),
   ("path_partition", ``TripletMax.path_partition),
   ("clear_count", ``TripletMax.clear_count),
   ("state_bound", ``TripletMax.state_bound),
   ("costs_exact", ``TripletMax.costs_exact),
   ("table_realized", ``TripletMax.table_realized),
   ("split_states", ``TripletMax.split_states),
   ("anchor_every", ``TripletMax.anchor_every),
   ("sparse_minimum", ``TripletMax.sparse_minimum),
   ("maxrf_exact", ``TripletMax.maxrf_exact),
   ("maxrf_threshold", ``TripletMax.maxrf_threshold)]

meta def solutionResults : List Name :=
  [``TripletMaxChallenge.lca_nontrivial_ne_leaf,
   ``TripletMaxChallenge.lca_trichotomy,
   ``TripletMaxChallenge.depth_count,
   ``TripletMaxChallenge.separated_iff,
   ``TripletMaxChallenge.reconciliation_identity,
   ``TripletMaxChallenge.rf_family,
   ``TripletMaxChallenge.dup_eq_mismatch,
   ``TripletMaxChallenge.tinyRF_eq,
   ``TripletMaxChallenge.rf_eq_twice_dup,
   ``TripletMaxChallenge.pruned_triplet,
   ``TripletMaxChallenge.local_table,
   ``TripletMaxChallenge.complement_length,
   ``TripletMaxChallenge.complement_usedTaxa,
   ``TripletMaxChallenge.complement_taxa_predicate,
   ``TripletMaxChallenge.common_taxon_preserved,
   ``TripletMaxChallenge.complement_block_count,
   ``TripletMaxChallenge.complement_dup_score,
   ``TripletMaxChallenge.complement_rf_score,
   ``TripletMaxChallenge.genes_union,
   ``TripletMaxChallenge.direct_dup,
   ``TripletMaxChallenge.minus_score,
   ``TripletMaxChallenge.dup_decision_reduction,
   ``TripletMaxChallenge.rf_decision_reduction,
   ``TripletMaxChallenge.restricted_dup_decision_reduction,
   ``TripletMaxChallenge.restricted_rf_decision_reduction,
   ``TripletMaxChallenge.minus_decision,
   ``TripletMaxChallenge.dup_order_iff,
   ``TripletMaxChallenge.exact_dup_gap,
   ``TripletMaxChallenge.combined_score,
   ``TripletMaxChallenge.combined_order_iff,
   ``TripletMaxChallenge.mixed_minus,
   ``TripletMaxChallenge.l_reduction_bounds_general,
   ``TripletMaxChallenge.approximation_transfer_general,
   ``TripletMaxChallenge.l_reduction_bounds,
   ``TripletMaxChallenge.approximation_transfer,
   ``TripletMaxChallenge.minus_scaled,
   ``TripletMaxChallenge.minus_gap,
   ``TripletMaxChallenge.affine_error,
   ``TripletMaxChallenge.cut_identity,
   ``TripletMaxChallenge.input_union,
   ``TripletMaxChallenge.cut_threshold,
   ``TripletMaxChallenge.complete_coal,
   ``TripletMaxChallenge.branch_bound,
   ``TripletMaxChallenge.branch_equal,
   ``TripletMaxChallenge.pair_bound,
   ``TripletMaxChallenge.pair_equal,
   ``TripletMaxChallenge.duplicate_combs,
   ``TripletMaxChallenge.complete_dup_decision,
   ``TripletMaxChallenge.depth_order,
   ``TripletMaxChallenge.optimal_comb,
   ``TripletMaxChallenge.order_exists,
   ``TripletMaxChallenge.anchored_half,
   ``TripletMaxChallenge.require_order,
   ``TripletMaxChallenge.fixed_profile,
   ``TripletMaxChallenge.guarded_combs,
   ``TripletMaxChallenge.complete_decision,
   ``TripletMaxChallenge.comb_decision,
   ``TripletMaxChallenge.full_rf_price,
   ``TripletMaxChallenge.path_partition,
   ``TripletMaxChallenge.clear_count,
   ``TripletMaxChallenge.state_bound,
   ``TripletMaxChallenge.costs_exact,
   ``TripletMaxChallenge.table_realized,
   ``TripletMaxChallenge.split_states,
   ``TripletMaxChallenge.anchor_every,
   ``TripletMaxChallenge.sparse_minimum,
   ``TripletMaxChallenge.maxrf_exact,
   ``TripletMaxChallenge.maxrf_threshold]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`TripletMax).isPrefixOf m && m != `TripletMax.Challenge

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
