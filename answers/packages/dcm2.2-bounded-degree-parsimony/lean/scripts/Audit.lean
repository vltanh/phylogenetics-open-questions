module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all OPR.ApproxDefs
import all OPR.Bounds
import all OPR.Budget
import all OPR.Claims
import all OPR.Condition
import all OPR.ConditionDefs
import all OPR.Cut
import all OPR.CutDefs
import all OPR.Defs
import all OPR.Distinct
import all OPR.Main
import all OPR.Radius
import all OPR.Reduction
import all OPR.Semantic
import all OPR.Sparsity
import all OPR.Stability
import all OPR.Structural
import all OPR.Solution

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
  [("fitch_attached_lower", ``OPR.fitch_attached_lower),
   ("fitch_attached_attains", ``OPR.fitch_attached_attains),
   ("fitch_isLeast", ``OPR.fitch_isLeast),
   ("unrooted_fitch_isLeast", ``OPR.unrooted_fitch_isLeast),
   ("ancestral_semantics", ``OPR.ancestral_semantics),
   ("binary_profile_budget_iff", ``OPR.binary_profile_budget_iff),
   ("clause_feasibility", ``OPR.clause_feasibility),
   ("valid_shape_classification", ``OPR.valid_shape_classification),
   ("tree_refines", ``OPR.tree_refines),
   ("all_refinements", ``OPR.all_refinements),
   ("refinement_coverage", ``OPR.refinement_coverage),
   ("resolution_leaves", ``OPR.resolution_leaves),
   ("degree_four_count", ``OPR.degree_four_count),
   ("input_certificate", ``OPR.input_certificate),
   ("baseCost_formula", ``OPR.baseCost_formula),
   ("comb_fitch", ``OPR.comb_fitch),
   ("tree_fitch_score", ``OPR.tree_fitch_score),
   ("exact_score", ``OPR.exact_score),
   ("sparse_balanced_data", ``OPR.sparse_balanced_data),
   ("completion_score_le", ``OPR.completion_score_le),
   ("full_reduction", ``OPR.full_reduction),
   ("satisfiable_iff_OPR", ``OPR.satisfiable_iff_OPR),
   ("cut_balance", ``OPR.cut_balance),
   ("edge_count", ``OPR.edge_count),
   ("edge_size", ``OPR.edge_size),
   ("cut_base", ``OPR.cut_base),
   ("cut_sparse", ``OPR.cut_sparse),
   ("distinct_characters", ``OPR.distinct_characters),
   ("column_errors", ``OPR.column_errors),
   ("distinct_taxa", ``OPR.distinct_taxa),
   ("cut_reduction", ``OPR.cut_reduction),
   ("passive_resolve", ``OPR.passive_resolve),
   ("site_agree_active", ``OPR.site_agree_active),
   ("active_distance_bound", ``OPR.active_distance_bound),
   ("local_influence", ``OPR.local_influence),
   ("row_decomposition", ``OPR.row_decomposition),
   ("optimizeRows_correct", ``OPR.optimizeRows_correct),
   ("unary_decomposition", ``OPR.unary_decomposition),
   ("radius_three_algorithm", ``OPR.radius_three_algorithm),
   ("conditioned_score", ``OPR.conditioned_score),
   ("conditioned_best", ``OPR.conditioned_best),
   ("search_le", ``OPR.search_le),
   ("cover_optimizer", ``OPR.cover_optimizer),
   ("cover_decision", ``OPR.cover_decision),
   ("score_lipschitz", ``OPR.score_lipschitz),
   ("one_site_bounds", ``OPR.one_site_bounds),
   ("aggregate_bounds", ``OPR.aggregate_bounds),
   ("aggregate_radius", ``OPR.aggregate_radius),
   ("ratio_bound", ``OPR.ratio_bound),
   ("total_tolerance", ``OPR.total_tolerance),
   ("all_cover", ``OPR.all_cover),
   ("approximation", ``OPR.approximation)]

meta def solutionResults : List Name :=
  [``OPRChallenge.fitch_attached_lower,
   ``OPRChallenge.fitch_attached_attains,
   ``OPRChallenge.fitch_isLeast,
   ``OPRChallenge.unrooted_fitch_isLeast,
   ``OPRChallenge.ancestral_semantics,
   ``OPRChallenge.binary_profile_budget_iff,
   ``OPRChallenge.clause_feasibility,
   ``OPRChallenge.valid_shape_classification,
   ``OPRChallenge.tree_refines,
   ``OPRChallenge.all_refinements,
   ``OPRChallenge.refinement_coverage,
   ``OPRChallenge.resolution_leaves,
   ``OPRChallenge.degree_four_count,
   ``OPRChallenge.input_certificate,
   ``OPRChallenge.baseCost_formula,
   ``OPRChallenge.comb_fitch,
   ``OPRChallenge.tree_fitch_score,
   ``OPRChallenge.exact_score,
   ``OPRChallenge.sparse_balanced_data,
   ``OPRChallenge.completion_score_le,
   ``OPRChallenge.full_reduction,
   ``OPRChallenge.satisfiable_iff_OPR,
   ``OPRChallenge.cut_balance,
   ``OPRChallenge.edge_count,
   ``OPRChallenge.edge_size,
   ``OPRChallenge.cut_base,
   ``OPRChallenge.cut_sparse,
   ``OPRChallenge.distinct_characters,
   ``OPRChallenge.column_errors,
   ``OPRChallenge.distinct_taxa,
   ``OPRChallenge.cut_reduction,
   ``OPRChallenge.passive_resolve,
   ``OPRChallenge.site_agree_active,
   ``OPRChallenge.active_distance_bound,
   ``OPRChallenge.local_influence,
   ``OPRChallenge.row_decomposition,
   ``OPRChallenge.optimizeRows_correct,
   ``OPRChallenge.unary_decomposition,
   ``OPRChallenge.radius_three_algorithm,
   ``OPRChallenge.conditioned_score,
   ``OPRChallenge.conditioned_best,
   ``OPRChallenge.search_le,
   ``OPRChallenge.cover_optimizer,
   ``OPRChallenge.cover_decision,
   ``OPRChallenge.score_lipschitz,
   ``OPRChallenge.one_site_bounds,
   ``OPRChallenge.aggregate_bounds,
   ``OPRChallenge.aggregate_radius,
   ``OPRChallenge.ratio_bound,
   ``OPRChallenge.total_tolerance,
   ``OPRChallenge.all_cover,
   ``OPRChallenge.approximation]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`OPR).isPrefixOf m && m != `OPR.Challenge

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
