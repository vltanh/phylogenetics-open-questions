module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all DistanceSplit.Bridge
import all DistanceSplit.BridgeDefs
import all DistanceSplit.Defs
import all DistanceSplit.LocusDefs
import all DistanceSplit.Main
import all DistanceSplit.Null
import all DistanceSplit.Recovery
import all DistanceSplit.Witness
import all DistanceSplit.Solution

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
  [("cut_bound", ``DistanceSplit.Gate.cut_bound),
   ("outside", ``DistanceSplit.Gate.outside),
   ("inside", ``DistanceSplit.Gate.inside),
   ("switched_cuts", ``DistanceSplit.Gate.switched_cuts),
   ("bridge_bound", ``DistanceSplit.Gate.bridge_bound),
   ("choices", ``DistanceSplit.Gate.choices),
   ("binary", ``DistanceSplit.Gate.binary),
   ("level", ``DistanceSplit.Gate.level),
   ("valid", ``DistanceSplit.Gate.valid),
   ("switched_table", ``DistanceSplit.Gate.switched_table),
   ("distance_table", ``DistanceSplit.Gate.distance_table),
   ("strict_table", ``DistanceSplit.Gate.strict_table),
   ("retained", ``DistanceSplit.Gate.retained),
   ("separates", ``DistanceSplit.Gate.separates),
   ("counterexample", ``DistanceSplit.Gate.counterexample),
   ("separation_radius", ``DistanceSplit.Gate.separation_radius),
   ("five_taxon_separator_table", ``DistanceSplit.five_taxon_separator_table),
   ("crossing_face", ``DistanceSplit.crossing_face),
   ("closure_preserves_separator", ``DistanceSplit.closure_preserves_separator),
   ("mean_pair_formula", ``DistanceSplit.mean_pair_formula),
   ("contribution_positive", ``DistanceSplit.contribution_positive),
   ("contribution_zero", ``DistanceSplit.contribution_zero),
   ("one_topology_four_point", ``DistanceSplit.one_topology_four_point),
   ("two_topology_unique_max", ``DistanceSplit.two_topology_unique_max),
   ("switching_weight_positive", ``DistanceSplit.switching_weight_positive),
   ("weight_sum", ``DistanceSplit.weight_sum),
   ("switching_weight_boundary", ``DistanceSplit.switching_weight_boundary),
   ("boundary_mean", ``DistanceSplit.boundary_mean),
   ("pair_poly_evaluation", ``DistanceSplit.pair_poly_evaluation),
   ("difference_at_boundary", ``DistanceSplit.difference_at_boundary),
   ("difference_poly_nonzero_witness", ``DistanceSplit.difference_poly_nonzero_witness),
   ("two_topologies_hit_pair", ``DistanceSplit.two_topologies_hit_pair),
   ("mixed_difference_nonzero", ``DistanceSplit.mixed_difference_nonzero),
   ("pair_indices_distinct", ``DistanceSplit.pair_indices_distinct),
   ("pair_indices_complete", ``DistanceSplit.pair_indices_complete),
   ("exception_polynomial_nonzero", ``DistanceSplit.exception_polynomial_nonzero),
   ("off_exception_pairwise", ``DistanceSplit.off_exception_pairwise),
   ("eval_specialize", ``DistanceSplit.eval_specialize),
   ("fixed_nonzero", ``DistanceSplit.fixed_nonzero),
   ("radial_finite", ``DistanceSplit.radial_finite),
   ("regular_poly", ``DistanceSplit.regular_poly),
   ("regular_exception", ``DistanceSplit.regular_exception),
   ("distinct_pair_sums_reject_four_point", ``DistanceSplit.distinct_pair_sums_reject_four_point),
   ("resolved_if_common", ``DistanceSplit.resolved_if_common),
   ("common_if_missing", ``DistanceSplit.common_if_missing),
   ("pointwise_agreement", ``DistanceSplit.pointwise_agreement),
   ("generic_agreement", ``DistanceSplit.generic_agreement),
   ("pair_sum_error", ``DistanceSplit.pair_sum_error),
   ("stable_pair_equality", ``DistanceSplit.stable_pair_equality),
   ("stable_pair_order", ``DistanceSplit.stable_pair_order)]

meta def solutionResults : List Name :=
  [``DistanceSplitChallenge.cut_bound,
   ``DistanceSplitChallenge.outside,
   ``DistanceSplitChallenge.inside,
   ``DistanceSplitChallenge.switched_cuts,
   ``DistanceSplitChallenge.bridge_bound,
   ``DistanceSplitChallenge.choices,
   ``DistanceSplitChallenge.binary,
   ``DistanceSplitChallenge.level,
   ``DistanceSplitChallenge.valid,
   ``DistanceSplitChallenge.switched_table,
   ``DistanceSplitChallenge.distance_table,
   ``DistanceSplitChallenge.strict_table,
   ``DistanceSplitChallenge.retained,
   ``DistanceSplitChallenge.separates,
   ``DistanceSplitChallenge.counterexample,
   ``DistanceSplitChallenge.separation_radius,
   ``DistanceSplitChallenge.five_taxon_separator_table,
   ``DistanceSplitChallenge.crossing_face,
   ``DistanceSplitChallenge.closure_preserves_separator,
   ``DistanceSplitChallenge.mean_pair_formula,
   ``DistanceSplitChallenge.contribution_positive,
   ``DistanceSplitChallenge.contribution_zero,
   ``DistanceSplitChallenge.one_topology_four_point,
   ``DistanceSplitChallenge.two_topology_unique_max,
   ``DistanceSplitChallenge.switching_weight_positive,
   ``DistanceSplitChallenge.weight_sum,
   ``DistanceSplitChallenge.switching_weight_boundary,
   ``DistanceSplitChallenge.boundary_mean,
   ``DistanceSplitChallenge.pair_poly_evaluation,
   ``DistanceSplitChallenge.difference_at_boundary,
   ``DistanceSplitChallenge.difference_poly_nonzero_witness,
   ``DistanceSplitChallenge.two_topologies_hit_pair,
   ``DistanceSplitChallenge.mixed_difference_nonzero,
   ``DistanceSplitChallenge.pair_indices_distinct,
   ``DistanceSplitChallenge.pair_indices_complete,
   ``DistanceSplitChallenge.exception_polynomial_nonzero,
   ``DistanceSplitChallenge.off_exception_pairwise,
   ``DistanceSplitChallenge.eval_specialize,
   ``DistanceSplitChallenge.fixed_nonzero,
   ``DistanceSplitChallenge.radial_finite,
   ``DistanceSplitChallenge.regular_poly,
   ``DistanceSplitChallenge.regular_exception,
   ``DistanceSplitChallenge.distinct_pair_sums_reject_four_point,
   ``DistanceSplitChallenge.resolved_if_common,
   ``DistanceSplitChallenge.common_if_missing,
   ``DistanceSplitChallenge.pointwise_agreement,
   ``DistanceSplitChallenge.generic_agreement,
   ``DistanceSplitChallenge.pair_sum_error,
   ``DistanceSplitChallenge.stable_pair_equality,
   ``DistanceSplitChallenge.stable_pair_order]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`DistanceSplit).isPrefixOf m && m != `DistanceSplit.Challenge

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
