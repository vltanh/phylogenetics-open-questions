module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all IndependentSwitching.Calibration
import all IndependentSwitching.Collisions
import all IndependentSwitching.Cube
import all IndependentSwitching.Cutoff
import all IndependentSwitching.Defs
import all IndependentSwitching.Elimination
import all IndependentSwitching.Exceptional
import all IndependentSwitching.FamilyDefs
import all IndependentSwitching.Fibre
import all IndependentSwitching.Histories
import all IndependentSwitching.Identifiability
import all IndependentSwitching.Kernel
import all IndependentSwitching.Landmarks
import all IndependentSwitching.Local
import all IndependentSwitching.LocalDefs
import all IndependentSwitching.Locus
import all IndependentSwitching.Lumping
import all IndependentSwitching.Main
import all IndependentSwitching.Minimal
import all IndependentSwitching.Mutation
import all IndependentSwitching.NamedRates
import all IndependentSwitching.Persistent
import all IndependentSwitching.PersistentDefs
import all IndependentSwitching.Phylogeny
import all IndependentSwitching.Profile
import all IndependentSwitching.ProfileDefs
import all IndependentSwitching.Profiles
import all IndependentSwitching.Quartet
import all IndependentSwitching.QuartetDefs
import all IndependentSwitching.Quotient
import all IndependentSwitching.Rates
import all IndependentSwitching.Rational
import all IndependentSwitching.ReducedDefs
import all IndependentSwitching.ResolutionDefs
import all IndependentSwitching.Spanning
import all IndependentSwitching.Tripod
import all IndependentSwitching.TripodDefs
import all IndependentSwitching.Walsh
import all IndependentSwitching.WalshDefs
import all IndependentSwitching.Words
import all IndependentSwitching.Solution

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
  [("feature_span_top", ``IndependentSwitching.feature_span_top),
   ("sameWordLaw_moments", ``IndependentSwitching.sameWordLaw_moments),
   ("hmm_identifiable", ``IndependentSwitching.hmm_identifiable),
   ("state_count_identifiable", ``IndependentSwitching.state_count_identifiable),
   ("finite_word_witness", ``IndependentSwitching.finite_word_witness),
   ("block_law", ``IndependentSwitching.block_law),
   ("block_identification", ``IndependentSwitching.block_identification),
   ("minimal_order", ``IndependentSwitching.minimal_order),
   ("bounded_competitor", ``IndependentSwitching.bounded_competitor),
   ("inverseSwitchingKernel_mul", ``IndependentSwitching.inverseSwitchingKernel_mul),
   ("switchingKernel_injective_iff", ``IndependentSwitching.switchingKernel_injective_iff),
   ("independent_switching_identifiable", ``IndependentSwitching.independent_switching_identifiable),
   ("fresh_coordinate_lumping", ``IndependentSwitching.fresh_coordinate_lumping),
   ("quotient_law", ``IndependentSwitching.quotient_law),
   ("binary_fair_fibre", ``IndependentSwitching.binary_fair_fibre),
   ("binary_fibre_interval", ``IndependentSwitching.binary_fibre_interval),
   ("fair_examples_same_word_law", ``IndependentSwitching.fair_examples_same_word_law),
   ("fair_examples_separated", ``IndependentSwitching.fair_examples_separated),
   ("fair_examples_not_emission_isomorphic", ``IndependentSwitching.fair_examples_not_emission_isomorphic),
   ("pair_law_contrast", ``IndependentSwitching.pair_law_contrast),
   ("ordered_history_unique", ``IndependentSwitching.ordered_history_unique),
   ("unknown_fidelity", ``IndependentSwitching.unknown_fidelity),
   ("power_solution", ``IndependentSwitching.power_solution),
   ("nonconstant_elimination", ``IndependentSwitching.nonconstant_elimination),
   ("exception_certificate", ``IndependentSwitching.exception_certificate),
   ("algebraic_exceptions", ``IndependentSwitching.algebraic_exceptions),
   ("joint_mutation", ``IndependentSwitching.joint_mutation),
   ("landmark_rates", ``IndependentSwitching.landmark_rates),
   ("fixed_fibre", ``IndependentSwitching.fixed_fibre),
   ("finite_fibre", ``IndependentSwitching.finite_fibre),
   ("generic_parameters", ``IndependentSwitching.generic_parameters),
   ("family_block_law", ``IndependentSwitching.family_block_law),
   ("family_identification", ``IndependentSwitching.family_identification),
   ("persistent_model", ``IndependentSwitching.persistent_model),
   ("persistent_equivalence", ``IndependentSwitching.persistent_equivalence),
   ("pure_comparison", ``IndependentSwitching.pure_comparison),
   ("tripod_identity", ``IndependentSwitching.tripod_identity),
   ("fresh_tripod", ``IndependentSwitching.fresh_tripod),
   ("tripod_identification", ``IndependentSwitching.tripod_identification),
   ("local_obstruction", ``IndependentSwitching.local_obstruction),
   ("quartet_identity", ``IndependentSwitching.quartet_identity),
   ("crossing_quartet", ``IndependentSwitching.crossing_quartet),
   ("spin_collapse", ``IndependentSwitching.spin_collapse),
   ("binary_identification", ``IndependentSwitching.binary_identification),
   ("walsh_orthogonal", ``IndependentSwitching.walsh_orthogonal),
   ("walsh_eigenvalue", ``IndependentSwitching.walsh_eigenvalue),
   ("walsh_equivalence", ``IndependentSwitching.walsh_equivalence),
   ("rate_coordinate", ``IndependentSwitching.rate_coordinate),
   ("cost_coordinate", ``IndependentSwitching.cost_coordinate),
   ("signed_product", ``IndependentSwitching.signed_product),
   ("rate_equations", ``IndependentSwitching.rate_equations),
   ("row_matching", ``IndependentSwitching.row_matching),
   ("collision_test", ``IndependentSwitching.collision_test),
   ("frozen_equivalence", ``IndependentSwitching.frozen_equivalence),
   ("collision_exists", ``IndependentSwitching.collision_exists),
   ("prescribed_matching", ``IndependentSwitching.prescribed_matching),
   ("prescribed_rates", ``IndependentSwitching.prescribed_rates),
   ("rate_data_exists", ``IndependentSwitching.rate_data_exists),
   ("collision_locus", ``IndependentSwitching.collision_locus),
   ("collision_candidates", ``IndependentSwitching.collision_candidates),
   ("matched_candidates", ``IndependentSwitching.matched_candidates)]

meta def solutionResults : List Name :=
  [``IndependentSwitchingChallenge.feature_span_top,
   ``IndependentSwitchingChallenge.sameWordLaw_moments,
   ``IndependentSwitchingChallenge.hmm_identifiable,
   ``IndependentSwitchingChallenge.state_count_identifiable,
   ``IndependentSwitchingChallenge.finite_word_witness,
   ``IndependentSwitchingChallenge.block_law,
   ``IndependentSwitchingChallenge.block_identification,
   ``IndependentSwitchingChallenge.minimal_order,
   ``IndependentSwitchingChallenge.bounded_competitor,
   ``IndependentSwitchingChallenge.inverseSwitchingKernel_mul,
   ``IndependentSwitchingChallenge.switchingKernel_injective_iff,
   ``IndependentSwitchingChallenge.independent_switching_identifiable,
   ``IndependentSwitchingChallenge.fresh_coordinate_lumping,
   ``IndependentSwitchingChallenge.quotient_law,
   ``IndependentSwitchingChallenge.binary_fair_fibre,
   ``IndependentSwitchingChallenge.binary_fibre_interval,
   ``IndependentSwitchingChallenge.fair_examples_same_word_law,
   ``IndependentSwitchingChallenge.fair_examples_separated,
   ``IndependentSwitchingChallenge.fair_examples_not_emission_isomorphic,
   ``IndependentSwitchingChallenge.pair_law_contrast,
   ``IndependentSwitchingChallenge.ordered_history_unique,
   ``IndependentSwitchingChallenge.unknown_fidelity,
   ``IndependentSwitchingChallenge.power_solution,
   ``IndependentSwitchingChallenge.nonconstant_elimination,
   ``IndependentSwitchingChallenge.exception_certificate,
   ``IndependentSwitchingChallenge.algebraic_exceptions,
   ``IndependentSwitchingChallenge.joint_mutation,
   ``IndependentSwitchingChallenge.landmark_rates,
   ``IndependentSwitchingChallenge.fixed_fibre,
   ``IndependentSwitchingChallenge.finite_fibre,
   ``IndependentSwitchingChallenge.generic_parameters,
   ``IndependentSwitchingChallenge.family_block_law,
   ``IndependentSwitchingChallenge.family_identification,
   ``IndependentSwitchingChallenge.persistent_model,
   ``IndependentSwitchingChallenge.persistent_equivalence,
   ``IndependentSwitchingChallenge.pure_comparison,
   ``IndependentSwitchingChallenge.tripod_identity,
   ``IndependentSwitchingChallenge.fresh_tripod,
   ``IndependentSwitchingChallenge.tripod_identification,
   ``IndependentSwitchingChallenge.local_obstruction,
   ``IndependentSwitchingChallenge.quartet_identity,
   ``IndependentSwitchingChallenge.crossing_quartet,
   ``IndependentSwitchingChallenge.spin_collapse,
   ``IndependentSwitchingChallenge.binary_identification,
   ``IndependentSwitchingChallenge.walsh_orthogonal,
   ``IndependentSwitchingChallenge.walsh_eigenvalue,
   ``IndependentSwitchingChallenge.walsh_equivalence,
   ``IndependentSwitchingChallenge.rate_coordinate,
   ``IndependentSwitchingChallenge.cost_coordinate,
   ``IndependentSwitchingChallenge.signed_product,
   ``IndependentSwitchingChallenge.rate_equations,
   ``IndependentSwitchingChallenge.row_matching,
   ``IndependentSwitchingChallenge.collision_test,
   ``IndependentSwitchingChallenge.frozen_equivalence,
   ``IndependentSwitchingChallenge.collision_exists,
   ``IndependentSwitchingChallenge.prescribed_matching,
   ``IndependentSwitchingChallenge.prescribed_rates,
   ``IndependentSwitchingChallenge.rate_data_exists,
   ``IndependentSwitchingChallenge.collision_locus,
   ``IndependentSwitchingChallenge.collision_candidates,
   ``IndependentSwitchingChallenge.matched_candidates]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`IndependentSwitching).isPrefixOf m && m != `IndependentSwitching.Challenge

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
