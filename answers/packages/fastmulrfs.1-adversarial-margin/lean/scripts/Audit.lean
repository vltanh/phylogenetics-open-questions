module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all FastMulRFS.BirthDeath
import all FastMulRFS.BoundaryHistory
import all FastMulRFS.CounterexampleDefs
import all FastMulRFS.CounterexampleEstimator
import all FastMulRFS.CounterexampleExpectation
import all FastMulRFS.CounterexampleFiniteCladeThree
import all FastMulRFS.CounterexampleFiniteCladeTwo
import all FastMulRFS.CounterexampleFiniteData
import all FastMulRFS.CounterexampleFiniteLength
import all FastMulRFS.CounterexampleFiniteRival
import all FastMulRFS.CounterexampleFiniteSplitThree
import all FastMulRFS.CounterexampleFiniteSplitTwo
import all FastMulRFS.CounterexampleGap
import all FastMulRFS.CounterexampleMain
import all FastMulRFS.CounterexampleThinning
import all FastMulRFS.CounterexampleTrees
import all FastMulRFS.CoverageDefs
import all FastMulRFS.CoverageMain
import all FastMulRFS.CoverageMarks
import all FastMulRFS.CoverageRates
import all FastMulRFS.CoverageSlices
import all FastMulRFS.Defs
import all FastMulRFS.Estimator
import all FastMulRFS.Examples
import all FastMulRFS.Main
import all FastMulRFS.Obstruction
import all FastMulRFS.Probability
import all FastMulRFS.Robustness
import all FastMulRFS.Splits
import all FastMulRFS.Solution

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("lem:influence", ``FastMulRFS.image_sdiff_card_le),
   ("lem:influence", ``FastMulRFS.score_gain_le),
   ("thm:full", ``FastMulRFS.full_profile_margin),
   ("thm:full", ``FastMulRFS.full_profile_unique),
   ("thm:split", ``FastMulRFS.split_profile_margin),
   ("thm:split", ``FastMulRFS.split_profile_unique),
   ("thm:split", ``FastMulRFS.truth_in_search_space),
   ("thm:split", ``FastMulRFS.fullMass_le_splitMass),
   ("thm:full", ``FastMulRFS.estimator_correct),
   ("thm:product", ``FastMulRFS.tail_le_moment),
   ("thm:product", ``FastMulRFS.category_pushforward),
   ("thm:product", ``FastMulRFS.estimator_error_bound),
   ("thm:product", ``FastMulRFS.tail_zeroq),
   ("thm:iid", ``FastMulRFS.optimal_factor),
   ("thm:iid", ``FastMulRFS.iid_optimal_bound),
   ("thm:iid", ``FastMulRFS.iid_geometric_bound),
   ("thm:iid", ``FastMulRFS.estimator_iid_consistent),
   ("prop:sharp", ``FastMulRFS.species0_splits),
   ("prop:sharp", ``FastMulRFS.species1_splits),
   ("prop:sharp", ``FastMulRFS.hidden0_splits),
   ("thm:ncm", ``FastMulRFS.hidden1_splits),
   ("prop:sharp", ``FastMulRFS.complementary_losses_realize_alternative),
   ("prop:sharp", ``FastMulRFS.tagged_duplication_erases),
   ("prop:sharp", ``FastMulRFS.quartet_mixture_gap),
   ("thm:ncm", ``FastMulRFS.cleanProbability_bounds),
   ("thm:ncm", ``FastMulRFS.noWitness_exact),
   ("thm:ncm", ``FastMulRFS.noWitness_half),
   ("thm:ncm", ``FastMulRFS.worldLaw_star_mass),
   ("thm:ncm", ``FastMulRFS.common_atom_error_bound),
   ("thm:ncm", ``FastMulRFS.selector_error_sum),
   ("thm:ncm", ``FastMulRFS.nonidentical_selector_obstruction),
   ("lem:boundary", ``FastMulRFS.bd_monochromatic_cuts),
   ("lem:boundary", ``FastMulRFS.boundary_compression_erasure),
   ("lem:boundary", ``FastMulRFS.boundary_erasure_prunes),
   ("lem:boundary", ``FastMulRFS.boundary_complete_compression),
   ("thm:rates", ``FastMulRFS.bd_noLoss_ratio_bounds),
   ("thm:rates", ``FastMulRFS.bd_noLoss_geometric),
   ("thm:rates", ``FastMulRFS.bd_endpoint_recursion),
   ("thm:rates", ``FastMulRFS.bd_recursion_from_endpoints),
   ("thm:rates", ``FastMulRFS.familyExpectation_all),
   ("thm:rates", ``FastMulRFS.bd_event_probability_bounds),
   ("thm:rates", ``FastMulRFS.bd_event_bounds_valid),
   ("thm:rates", ``FastMulRFS.estimator_parameter_tilt),
   ("thm:rates", ``FastMulRFS.birth_death_rate_consistency),
   ("thm:ascertainment", ``FastMulRFS.conditioned_event_mass),
   ("thm:ascertainment", ``FastMulRFS.conditioned_probability_bounds),
   ("thm:ascertainment", ``FastMulRFS.conditioned_parameter_consistency),
   ("lem:yhk", ``FastMulRFS.Counterexample.candidate_split_sets),
   ("lem:yhk", ``FastMulRFS.Counterexample.candidate_one_split),
   ("lem:yhk", ``FastMulRFS.Counterexample.score_difference_bounds),
   ("lem:yhk", ``FastMulRFS.Counterexample.partial_split_histograms),
   ("lem:yhk", ``FastMulRFS.Counterexample.yule_six_counts),
   ("lem:yhk", ``FastMulRFS.Counterexample.rival_complete_count),
   ("lem:yhk", ``FastMulRFS.Counterexample.yule_six_probabilities),
   ("lem:yhk", ``FastMulRFS.Counterexample.six_distinct_signal),
   ("lem:yhk", ``FastMulRFS.Counterexample.partial_exchangeable_cancellation),
   ("lem:yhk", ``FastMulRFS.Counterexample.full_six_score_difference),
   ("lem:yhk", ``FastMulRFS.Counterexample.full_six_expectation),
   ("lem:thinning", ``FastMulRFS.Counterexample.multiple_species_bound),
   ("lem:thinning", ``FastMulRFS.Counterexample.defect_bound),
   ("lem:thinning", ``FastMulRFS.Counterexample.thinning_pgf_decomposition),
   ("lem:thinning", ``FastMulRFS.Counterexample.thinning_tail),
   ("lem:thinning", ``FastMulRFS.Counterexample.thinning_normalized),
   ("lem:thinning", ``FastMulRFS.Counterexample.parameter_thinning_bounds),
   ("lem:thinning", ``FastMulRFS.Counterexample.coupling_parameter_identity),
   ("lem:thinning", ``FastMulRFS.Counterexample.parameter_defect_bound),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.rival_witness_positive),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.coupling_score_bound),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.ideal_score_assembly),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.counterexample_gap_bound),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.explicit_10000_gap),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.adverse_event_cover),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.estimator_true_probability_bound),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.estimator_iid_inconsistent),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.seven_taxon_positive_drift),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.seven_taxon_small_adverse),
   ("thm:countertransfer", ``FastMulRFS.Counterexample.seven_taxon_inconsistent),
   ("thm:nothreshold", ``FastMulRFS.Counterexample.retained_adverse_bound),
   ("thm:nothreshold", ``FastMulRFS.Counterexample.retained_adverse_vanishes),
   ("thm:nothreshold", ``FastMulRFS.Counterexample.conditioned_score_difference),
   ("thm:nothreshold", ``FastMulRFS.Counterexample.retained_seven_taxon_inconsistent),
   ("thm:nothreshold", ``FastMulRFS.Counterexample.no_absolute_adverse_threshold),
   ("lem:marks", ``FastMulRFS.Counterexample.marked_clade_margin),
   ("lem:marks", ``FastMulRFS.Counterexample.coverage_restrictions),
   ("thm:coverage", ``FastMulRFS.Counterexample.coverage_ideal_margin),
   ("thm:coverage", ``FastMulRFS.Counterexample.dense_defect_and_absence),
   ("thm:coverage", ``FastMulRFS.Counterexample.dense_mass_bounds),
   ("thm:coverage", ``FastMulRFS.Counterexample.dense_visibility_bound),
   ("thm:coverage", ``FastMulRFS.Counterexample.coverage_acceptance),
   ("thm:coverage", ``FastMulRFS.Counterexample.coverage_actual_margin),
   ("thm:coverage", ``FastMulRFS.Counterexample.coverage_filtered_failure)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/FastMulRFS/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``FastMulRFSChallenge.image_sdiff_card_le,
   ``FastMulRFSChallenge.score_gain_le,
   ``FastMulRFSChallenge.full_profile_margin,
   ``FastMulRFSChallenge.full_profile_unique,
   ``FastMulRFSChallenge.split_profile_margin,
   ``FastMulRFSChallenge.split_profile_unique,
   ``FastMulRFSChallenge.truth_in_search_space,
   ``FastMulRFSChallenge.fullMass_le_splitMass,
   ``FastMulRFSChallenge.estimator_correct,
   ``FastMulRFSChallenge.tail_le_moment,
   ``FastMulRFSChallenge.category_pushforward,
   ``FastMulRFSChallenge.estimator_error_bound,
   ``FastMulRFSChallenge.tail_zeroq,
   ``FastMulRFSChallenge.optimal_factor,
   ``FastMulRFSChallenge.iid_optimal_bound,
   ``FastMulRFSChallenge.iid_geometric_bound,
   ``FastMulRFSChallenge.estimator_iid_consistent,
   ``FastMulRFSChallenge.species0_splits,
   ``FastMulRFSChallenge.species1_splits,
   ``FastMulRFSChallenge.hidden0_splits,
   ``FastMulRFSChallenge.hidden1_splits,
   ``FastMulRFSChallenge.complementary_losses_realize_alternative,
   ``FastMulRFSChallenge.tagged_duplication_erases,
   ``FastMulRFSChallenge.quartet_mixture_gap,
   ``FastMulRFSChallenge.cleanProbability_bounds,
   ``FastMulRFSChallenge.noWitness_exact,
   ``FastMulRFSChallenge.noWitness_half,
   ``FastMulRFSChallenge.worldLaw_star_mass,
   ``FastMulRFSChallenge.common_atom_error_bound,
   ``FastMulRFSChallenge.selector_error_sum,
   ``FastMulRFSChallenge.nonidentical_selector_obstruction,
   ``FastMulRFSChallenge.bd_monochromatic_cuts,
   ``FastMulRFSChallenge.boundary_compression_erasure,
   ``FastMulRFSChallenge.boundary_erasure_prunes,
   ``FastMulRFSChallenge.boundary_complete_compression,
   ``FastMulRFSChallenge.bd_noLoss_ratio_bounds,
   ``FastMulRFSChallenge.bd_noLoss_geometric,
   ``FastMulRFSChallenge.bd_endpoint_recursion,
   ``FastMulRFSChallenge.bd_recursion_from_endpoints,
   ``FastMulRFSChallenge.familyExpectation_all,
   ``FastMulRFSChallenge.bd_event_probability_bounds,
   ``FastMulRFSChallenge.bd_event_bounds_valid,
   ``FastMulRFSChallenge.estimator_parameter_tilt,
   ``FastMulRFSChallenge.birth_death_rate_consistency,
   ``FastMulRFSChallenge.conditioned_event_mass,
   ``FastMulRFSChallenge.conditioned_probability_bounds,
   ``FastMulRFSChallenge.conditioned_parameter_consistency,
   ``FastMulRFSChallenge.candidate_split_sets,
   ``FastMulRFSChallenge.candidate_one_split,
   ``FastMulRFSChallenge.score_difference_bounds,
   ``FastMulRFSChallenge.partial_split_histograms,
   ``FastMulRFSChallenge.yule_six_counts,
   ``FastMulRFSChallenge.rival_complete_count,
   ``FastMulRFSChallenge.yule_six_probabilities,
   ``FastMulRFSChallenge.six_distinct_signal,
   ``FastMulRFSChallenge.partial_exchangeable_cancellation,
   ``FastMulRFSChallenge.full_six_score_difference,
   ``FastMulRFSChallenge.full_six_expectation,
   ``FastMulRFSChallenge.multiple_species_bound,
   ``FastMulRFSChallenge.defect_bound,
   ``FastMulRFSChallenge.thinning_pgf_decomposition,
   ``FastMulRFSChallenge.thinning_tail,
   ``FastMulRFSChallenge.thinning_normalized,
   ``FastMulRFSChallenge.parameter_thinning_bounds,
   ``FastMulRFSChallenge.coupling_parameter_identity,
   ``FastMulRFSChallenge.parameter_defect_bound,
   ``FastMulRFSChallenge.rival_witness_positive,
   ``FastMulRFSChallenge.coupling_score_bound,
   ``FastMulRFSChallenge.ideal_score_assembly,
   ``FastMulRFSChallenge.counterexample_gap_bound,
   ``FastMulRFSChallenge.explicit_10000_gap,
   ``FastMulRFSChallenge.adverse_event_cover,
   ``FastMulRFSChallenge.estimator_true_probability_bound,
   ``FastMulRFSChallenge.estimator_iid_inconsistent,
   ``FastMulRFSChallenge.seven_taxon_positive_drift,
   ``FastMulRFSChallenge.seven_taxon_small_adverse,
   ``FastMulRFSChallenge.seven_taxon_inconsistent,
   ``FastMulRFSChallenge.retained_adverse_bound,
   ``FastMulRFSChallenge.retained_adverse_vanishes,
   ``FastMulRFSChallenge.conditioned_score_difference,
   ``FastMulRFSChallenge.retained_seven_taxon_inconsistent,
   ``FastMulRFSChallenge.no_absolute_adverse_threshold,
   ``FastMulRFSChallenge.marked_clade_margin,
   ``FastMulRFSChallenge.coverage_restrictions,
   ``FastMulRFSChallenge.coverage_ideal_margin,
   ``FastMulRFSChallenge.dense_defect_and_absence,
   ``FastMulRFSChallenge.dense_mass_bounds,
   ``FastMulRFSChallenge.dense_visibility_bound,
   ``FastMulRFSChallenge.coverage_acceptance,
   ``FastMulRFSChallenge.coverage_actual_margin,
   ``FastMulRFSChallenge.coverage_filtered_failure]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Library and Solution modules participating in the audit. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`FastMulRFS).isPrefixOf m && m != `FastMulRFS.Challenge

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
