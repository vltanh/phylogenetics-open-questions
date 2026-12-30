module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all TripletPareto.Agreement
import all TripletPareto.Anchor
import all TripletPareto.AnchorCertificate
import all TripletPareto.AnchorData
import all TripletPareto.Certificate
import all TripletPareto.Classification
import all TripletPareto.Combinatorics
import all TripletPareto.Comparisons
import all TripletPareto.Counterexample
import all TripletPareto.Counts
import all TripletPareto.Coverage
import all TripletPareto.Defs
import all TripletPareto.Distinct
import all TripletPareto.Dominance
import all TripletPareto.Examples
import all TripletPareto.Faithful
import all TripletPareto.Five
import all TripletPareto.FiveData
import all TripletPareto.FiveFacts
import all TripletPareto.FiveHierarchy
import all TripletPareto.Forced
import all TripletPareto.Grown
import all TripletPareto.Hierarchy
import all TripletPareto.HierarchyData
import all TripletPareto.LiftData
import all TripletPareto.Main
import all TripletPareto.MaxScore
import all TripletPareto.Minimal
import all TripletPareto.PackData
import all TripletPareto.Packing
import all TripletPareto.Patterns
import all TripletPareto.Profiles
import all TripletPareto.Refine
import all TripletPareto.Refinement
import all TripletPareto.Rows3
import all TripletPareto.Rows4
import all TripletPareto.Rows5
import all TripletPareto.Rows6a
import all TripletPareto.Rows6b
import all TripletPareto.Rows6c
import all TripletPareto.ScoreData
import all TripletPareto.ShapeData
import all TripletPareto.Skeleton
import all TripletPareto.SmallCodes
import all TripletPareto.SmallData
import all TripletPareto.TableCheck
import all TripletPareto.Ties
import all TripletPareto.Tiny
import all TripletPareto.Unique
import all TripletPareto
import all TripletPareto.Solution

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
  [("agreement_profile", ``TripletPareto.agreement_profile),
   ("weights_correct", ``TripletPareto.weights_correct),
   ("fitScore_eq_score", ``TripletPareto.fitScore_eq_score),
   ("fitScore_le_rawScore", ``TripletPareto.fitScore_le_rawScore),
   ("split_certificate", ``TripletPareto.split_certificate),
   ("rawScore_le_upper", ``TripletPareto.rawScore_le_upper),
   ("fitScore_le_36", ``TripletPareto.fitScore_le_36),
   ("witness_score", ``TripletPareto.witness_score),
   ("input_scores", ``TripletPareto.input_scores),
   ("input_triple_counts", ``TripletPareto.input_triple_counts),
   ("pareto_counterexample", ``TripletPareto.pareto_counterexample),
   ("two_inputs", ``TripletPareto.two_inputs),
   ("force_cluster", ``TripletPareto.force_cluster),
   ("same_from_triples", ``TripletPareto.same_from_triples),
   ("six_refinement", ``TripletPareto.six_refinement),
   ("anchor_certificate", ``TripletPareto.anchor_certificate),
   ("adjusted_bound", ``TripletPareto.adjusted_bound),
   ("projected_bounds", ``TripletPareto.projected_bounds),
   ("grown_binary", ``TripletPareto.grown_binary),
   ("copy_display", ``TripletPareto.copy_display),
   ("extra_display", ``TripletPareto.extra_display),
   ("extra_size", ``TripletPareto.extra_size),
   ("input_properties", ``TripletPareto.input_properties),
   ("profile_distinct", ``TripletPareto.profile_distinct),
   ("score_formula", ``TripletPareto.score_formula),
   ("listed_nodup", ``TripletPareto.listed_nodup),
   ("supported_list", ``TripletPareto.supported_list),
   ("fit_formula", ``TripletPareto.fit_formula),
   ("score_bound", ``TripletPareto.score_bound),
   ("witness_attains", ``TripletPareto.witness_attains),
   ("first_attains", ``TripletPareto.first_attains),
   ("witness_maximizes", ``TripletPareto.witness_maximizes),
   ("exclusion_bound", ``TripletPareto.exclusion_bound),
   ("exact_loss", ``TripletPareto.exact_loss),
   ("robust_reversal", ``TripletPareto.robust_reversal),
   ("optimal_pinned", ``TripletPareto.optimal_pinned),
   ("force_front", ``TripletPareto.force_front),
   ("force_shape", ``TripletPareto.force_shape),
   ("unique_shape", ``TripletPareto.unique_shape),
   ("shared_shape", ``TripletPareto.shared_shape),
   ("star_reversal", ``TripletPareto.star_reversal),
   ("family_counterexample", ``TripletPareto.family_counterexample),
   ("seven_scores", ``TripletPareto.seven_scores),
   ("triplet_fit_counterexample", ``TripletPareto.triplet_fit_counterexample),
   ("sharp_deficit", ``TripletPareto.sharp_deficit),
   ("pattern_mem", ``TripletPareto.pattern_mem),
   ("pattern_realized", ``TripletPareto.pattern_realized),
   ("dominating_mixture", ``TripletPareto.dominating_mixture),
   ("small_dominance", ``TripletPareto.small_dominance),
   ("small_exception", ``TripletPareto.small_exception),
   ("optimal_inputs", ``TripletPareto.optimal_inputs),
   ("balanced_iff", ``TripletPareto.balanced_iff),
   ("unsupported_improves", ``TripletPareto.unsupported_improves),
   ("five_checked", ``TripletPareto.five_checked),
   ("five_bound", ``TripletPareto.five_bound),
   ("unsupported_five", ``TripletPareto.unsupported_five)]

meta def solutionResults : List Name :=
  [``TripletParetoChallenge.agreement_profile,
   ``TripletParetoChallenge.weights_correct,
   ``TripletParetoChallenge.fitScore_eq_score,
   ``TripletParetoChallenge.fitScore_le_rawScore,
   ``TripletParetoChallenge.split_certificate,
   ``TripletParetoChallenge.rawScore_le_upper,
   ``TripletParetoChallenge.fitScore_le_36,
   ``TripletParetoChallenge.witness_score,
   ``TripletParetoChallenge.input_scores,
   ``TripletParetoChallenge.input_triple_counts,
   ``TripletParetoChallenge.pareto_counterexample,
   ``TripletParetoChallenge.two_inputs,
   ``TripletParetoChallenge.force_cluster,
   ``TripletParetoChallenge.same_from_triples,
   ``TripletParetoChallenge.six_refinement,
   ``TripletParetoChallenge.anchor_certificate,
   ``TripletParetoChallenge.adjusted_bound,
   ``TripletParetoChallenge.projected_bounds,
   ``TripletParetoChallenge.grown_binary,
   ``TripletParetoChallenge.copy_display,
   ``TripletParetoChallenge.extra_display,
   ``TripletParetoChallenge.extra_size,
   ``TripletParetoChallenge.input_properties,
   ``TripletParetoChallenge.profile_distinct,
   ``TripletParetoChallenge.score_formula,
   ``TripletParetoChallenge.listed_nodup,
   ``TripletParetoChallenge.supported_list,
   ``TripletParetoChallenge.fit_formula,
   ``TripletParetoChallenge.score_bound,
   ``TripletParetoChallenge.witness_attains,
   ``TripletParetoChallenge.first_attains,
   ``TripletParetoChallenge.witness_maximizes,
   ``TripletParetoChallenge.exclusion_bound,
   ``TripletParetoChallenge.exact_loss,
   ``TripletParetoChallenge.robust_reversal,
   ``TripletParetoChallenge.optimal_pinned,
   ``TripletParetoChallenge.force_front,
   ``TripletParetoChallenge.force_shape,
   ``TripletParetoChallenge.unique_shape,
   ``TripletParetoChallenge.shared_shape,
   ``TripletParetoChallenge.star_reversal,
   ``TripletParetoChallenge.family_counterexample,
   ``TripletParetoChallenge.seven_scores,
   ``TripletParetoChallenge.triplet_fit_counterexample,
   ``TripletParetoChallenge.sharp_deficit,
   ``TripletParetoChallenge.pattern_mem,
   ``TripletParetoChallenge.pattern_realized,
   ``TripletParetoChallenge.dominating_mixture,
   ``TripletParetoChallenge.small_dominance,
   ``TripletParetoChallenge.small_exception,
   ``TripletParetoChallenge.optimal_inputs,
   ``TripletParetoChallenge.balanced_iff,
   ``TripletParetoChallenge.unsupported_improves,
   ``TripletParetoChallenge.five_checked,
   ``TripletParetoChallenge.five_bound,
   ``TripletParetoChallenge.unsupported_five]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`TripletPareto).isPrefixOf m && m != `TripletPareto.Challenge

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
