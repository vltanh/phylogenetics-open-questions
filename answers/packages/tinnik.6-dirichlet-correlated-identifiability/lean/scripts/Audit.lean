module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all CorrelatedToB.Boundary
import all CorrelatedToB.Certificates
import all CorrelatedToB.Defs
import all CorrelatedToB.Detection
import all CorrelatedToB.Displayed
import all CorrelatedToB.Expansion
import all CorrelatedToB.Fixed
import all CorrelatedToB.Gain
import all CorrelatedToB.GapDefs
import all CorrelatedToB.Integral
import all CorrelatedToB.IntegralDefs
import all CorrelatedToB.Kernel
import all CorrelatedToB.Main
import all CorrelatedToB.Moments
import all CorrelatedToB.NetworkDefs
import all CorrelatedToB.Panel
import all CorrelatedToB.Programs
import all CorrelatedToB.Routing
import all CorrelatedToB.Sample
import all CorrelatedToB.SampleDefs
import all CorrelatedToB.Switching
import all CorrelatedToB.Transfer
import all CorrelatedToB.UrnDefs
import all CorrelatedToB.Vary
import all CorrelatedToB.VectorLaw
import all CorrelatedToB.Solution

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
  [("draw_stochastic", ``CorrelatedToB.draw_stochastic),
   ("route_permutation", ``CorrelatedToB.route_permutation),
   ("routing_completion_mass", ``CorrelatedToB.routing_completion_mass),
   ("routing_vertices", ``CorrelatedToB.routing_vertices),
   ("single_lineage", ``CorrelatedToB.single_lineage),
   ("independent_draw", ``CorrelatedToB.independent_draw),
   ("common_pure_draw", ``CorrelatedToB.common_pure_draw),
   ("program_polynomial", ``CorrelatedToB.program_polynomial),
   ("program_unitInterval", ``CorrelatedToB.program_unitInterval),
   ("first_merger_mass", ``CorrelatedToB.first_merger_mass),
   ("one_lineage_program", ``CorrelatedToB.one_lineage_program),
   ("complementary_mergers", ``CorrelatedToB.complementary_mergers),
   ("unique_bad_mixing", ``CorrelatedToB.unique_bad_mixing),
   ("two_choice_gap", ``CorrelatedToB.two_choice_gap),
   ("long_cut_excess", ``CorrelatedToB.long_cut_excess),
   ("bounded_gap", ``CorrelatedToB.bounded_gap),
   ("finite_noncut_certificate", ``CorrelatedToB.finite_noncut_certificate),
   ("uniform_noncut_certificate", ``CorrelatedToB.uniform_noncut_certificate),
   ("coalescent_family", ``CorrelatedToB.coalescent_family),
   ("mixture_family", ``CorrelatedToB.mixture_family),
   ("switch_quartet", ``CorrelatedToB.switch_quartet),
   ("displayed_split", ``CorrelatedToB.displayed_split),
   ("displayed_family", ``CorrelatedToB.displayed_family),
   ("comparison_witness", ``CorrelatedToB.comparison_witness),
   ("generic_detection", ``CorrelatedToB.generic_detection),
   ("fixed_detection", ``CorrelatedToB.fixed_detection),
   ("reconstruct_detectable", ``CorrelatedToB.reconstruct_detectable),
   ("recover_family", ``CorrelatedToB.recover_family),
   ("fixed_recovery", ``CorrelatedToB.fixed_recovery),
   ("binary_moment", ``CorrelatedToB.binary_moment),
   ("vary_metric", ``CorrelatedToB.vary_metric),
   ("transform_history", ``CorrelatedToB.transform_history),
   ("linear_transfer", ``CorrelatedToB.linear_transfer),
   ("local_symmetry", ``CorrelatedToB.local_symmetry),
   ("local_total", ``CorrelatedToB.local_total),
   ("local_corner", ``CorrelatedToB.local_corner),
   ("vector_family", ``CorrelatedToB.vector_family),
   ("local_dist", ``CorrelatedToB.local_dist),
   ("local_strict", ``CorrelatedToB.local_strict),
   ("local_full", ``CorrelatedToB.local_full),
   ("local_unique", ``CorrelatedToB.local_unique),
   ("integrated_expansion", ``CorrelatedToB.integrated_expansion),
   ("distribution_expansion", ``CorrelatedToB.distribution_expansion),
   ("integral_cf", ``CorrelatedToB.integral_cf),
   ("integral_family", ``CorrelatedToB.integral_family),
   ("integral_law", ``CorrelatedToB.integral_law),
   ("replace_parent", ``CorrelatedToB.replace_parent),
   ("one_variable", ``CorrelatedToB.one_variable),
   ("switch_affine", ``CorrelatedToB.switch_affine),
   ("tree_excess", ``CorrelatedToB.tree_excess),
   ("switch_excess", ``CorrelatedToB.switch_excess),
   ("balanced_gap", ``CorrelatedToB.balanced_gap),
   ("best_margin", ``CorrelatedToB.best_margin),
   ("uniform_witness", ``CorrelatedToB.uniform_witness),
   ("mean_gap", ``CorrelatedToB.mean_gap),
   ("integral_gap", ``CorrelatedToB.integral_gap),
   ("cut_tail_one", ``CorrelatedToB.cut_tail_one),
   ("pure_line", ``CorrelatedToB.pure_line),
   ("supported_cut", ``CorrelatedToB.supported_cut),
   ("design_levels", ``CorrelatedToB.design_levels),
   ("reject_blob", ``CorrelatedToB.reject_blob),
   ("quartet_limit", ``CorrelatedToB.quartet_limit),
   ("iid_consistency", ``CorrelatedToB.iid_consistency),
   ("panel_factors", ``CorrelatedToB.panel_factors),
   ("panel_dist", ``CorrelatedToB.panel_dist),
   ("panel_unique", ``CorrelatedToB.panel_unique),
   ("panel_family", ``CorrelatedToB.panel_family),
   ("panel_supported", ``CorrelatedToB.panel_supported),
   ("panel_consistency", ``CorrelatedToB.panel_consistency),
   ("panel_generic", ``CorrelatedToB.panel_generic),
   ("panel_fixed", ``CorrelatedToB.panel_fixed),
   ("integral_consistency", ``CorrelatedToB.integral_consistency),
   ("integral_generic", ``CorrelatedToB.integral_generic),
   ("integral_fixed", ``CorrelatedToB.integral_fixed)]

meta def solutionResults : List Name :=
  [``CorrelatedToBChallenge.draw_stochastic,
   ``CorrelatedToBChallenge.route_permutation,
   ``CorrelatedToBChallenge.routing_completion_mass,
   ``CorrelatedToBChallenge.routing_vertices,
   ``CorrelatedToBChallenge.single_lineage,
   ``CorrelatedToBChallenge.independent_draw,
   ``CorrelatedToBChallenge.common_pure_draw,
   ``CorrelatedToBChallenge.program_polynomial,
   ``CorrelatedToBChallenge.program_unitInterval,
   ``CorrelatedToBChallenge.first_merger_mass,
   ``CorrelatedToBChallenge.one_lineage_program,
   ``CorrelatedToBChallenge.complementary_mergers,
   ``CorrelatedToBChallenge.unique_bad_mixing,
   ``CorrelatedToBChallenge.two_choice_gap,
   ``CorrelatedToBChallenge.long_cut_excess,
   ``CorrelatedToBChallenge.bounded_gap,
   ``CorrelatedToBChallenge.finite_noncut_certificate,
   ``CorrelatedToBChallenge.uniform_noncut_certificate,
   ``CorrelatedToBChallenge.coalescent_family,
   ``CorrelatedToBChallenge.mixture_family,
   ``CorrelatedToBChallenge.switch_quartet,
   ``CorrelatedToBChallenge.displayed_split,
   ``CorrelatedToBChallenge.displayed_family,
   ``CorrelatedToBChallenge.comparison_witness,
   ``CorrelatedToBChallenge.generic_detection,
   ``CorrelatedToBChallenge.fixed_detection,
   ``CorrelatedToBChallenge.reconstruct_detectable,
   ``CorrelatedToBChallenge.recover_family,
   ``CorrelatedToBChallenge.fixed_recovery,
   ``CorrelatedToBChallenge.binary_moment,
   ``CorrelatedToBChallenge.vary_metric,
   ``CorrelatedToBChallenge.transform_history,
   ``CorrelatedToBChallenge.linear_transfer,
   ``CorrelatedToBChallenge.local_symmetry,
   ``CorrelatedToBChallenge.local_total,
   ``CorrelatedToBChallenge.local_corner,
   ``CorrelatedToBChallenge.vector_family,
   ``CorrelatedToBChallenge.local_dist,
   ``CorrelatedToBChallenge.local_strict,
   ``CorrelatedToBChallenge.local_full,
   ``CorrelatedToBChallenge.local_unique,
   ``CorrelatedToBChallenge.integrated_expansion,
   ``CorrelatedToBChallenge.distribution_expansion,
   ``CorrelatedToBChallenge.integral_cf,
   ``CorrelatedToBChallenge.integral_family,
   ``CorrelatedToBChallenge.integral_law,
   ``CorrelatedToBChallenge.replace_parent,
   ``CorrelatedToBChallenge.one_variable,
   ``CorrelatedToBChallenge.switch_affine,
   ``CorrelatedToBChallenge.tree_excess,
   ``CorrelatedToBChallenge.switch_excess,
   ``CorrelatedToBChallenge.balanced_gap,
   ``CorrelatedToBChallenge.best_margin,
   ``CorrelatedToBChallenge.uniform_witness,
   ``CorrelatedToBChallenge.mean_gap,
   ``CorrelatedToBChallenge.integral_gap,
   ``CorrelatedToBChallenge.cut_tail_one,
   ``CorrelatedToBChallenge.pure_line,
   ``CorrelatedToBChallenge.supported_cut,
   ``CorrelatedToBChallenge.design_levels,
   ``CorrelatedToBChallenge.reject_blob,
   ``CorrelatedToBChallenge.quartet_limit,
   ``CorrelatedToBChallenge.iid_consistency,
   ``CorrelatedToBChallenge.panel_factors,
   ``CorrelatedToBChallenge.panel_dist,
   ``CorrelatedToBChallenge.panel_unique,
   ``CorrelatedToBChallenge.panel_family,
   ``CorrelatedToBChallenge.panel_supported,
   ``CorrelatedToBChallenge.panel_consistency,
   ``CorrelatedToBChallenge.panel_generic,
   ``CorrelatedToBChallenge.panel_fixed,
   ``CorrelatedToBChallenge.integral_consistency,
   ``CorrelatedToBChallenge.integral_generic,
   ``CorrelatedToBChallenge.integral_fixed]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`CorrelatedToB).isPrefixOf m && m != `CorrelatedToB.Challenge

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
