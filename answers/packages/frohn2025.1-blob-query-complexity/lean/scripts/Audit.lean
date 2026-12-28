module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all BlobQueries.Adversary
import all BlobQueries.AdversaryDefs
import all BlobQueries.Amortization
import all BlobQueries.Assemble
import all BlobQueries.Barrier
import all BlobQueries.Biological
import all BlobQueries.Boundary
import all BlobQueries.CFDecoder
import all BlobQueries.CFDefs
import all BlobQueries.Capped
import all BlobQueries.CappedDefs
import all BlobQueries.Columns
import all BlobQueries.Compression
import all BlobQueries.Concentration
import all BlobQueries.Consensus
import all BlobQueries.ConsensusDefs
import all BlobQueries.Counted
import all BlobQueries.CountedDefs
import all BlobQueries.Defs
import all BlobQueries.Disjoint
import all BlobQueries.Displayed
import all BlobQueries.Double
import all BlobQueries.DoubleDefs
import all BlobQueries.Entry
import all BlobQueries.Expansion
import all BlobQueries.ExpansionDefs
import all BlobQueries.Fan
import all BlobQueries.GraphDefs
import all BlobQueries.Hierarchy
import all BlobQueries.HierarchyDefs
import all BlobQueries.Inference
import all BlobQueries.InferenceDefs
import all BlobQueries.Joined
import all BlobQueries.Linear
import all BlobQueries.LowerBound
import all BlobQueries.Main
import all BlobQueries.Necessary
import all BlobQueries.Network
import all BlobQueries.Oracle
import all BlobQueries.OracleDefs
import all BlobQueries.Probe
import all BlobQueries.ProbeDefs
import all BlobQueries.Reconstruct
import all BlobQueries.ReconstructDefs
import all BlobQueries.Routes
import all BlobQueries.RoutesDefs
import all BlobQueries.Sample
import all BlobQueries.SampleDefs
import all BlobQueries.Scheduler
import all BlobQueries.SchedulerDefs
import all BlobQueries.Search
import all BlobQueries.StatisticalReconstruction
import all BlobQueries.Table
import all BlobQueries.TableDefs
import all BlobQueries.Tournament
import all BlobQueries.TraceReplay
import all BlobQueries.WeightedReplay
import all BlobQueries.Solution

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
  [("barrier_of_meet", ``BlobQueries.Network.barrier_of_meet),
   ("arms_meet", ``BlobQueries.Network.arms_meet),
   ("common_controls", ``BlobQueries.Network.common_controls),
   ("controls_split", ``BlobQueries.Network.controls_split),
   ("split_iff_common", ``BlobQueries.Network.split_iff_common),
   ("cut_iff_anchors", ``BlobQueries.Consensus.cut_iff_anchors),
   ("branches_fan", ``BlobQueries.Consensus.branches_fan),
   ("cut_as_branch", ``BlobQueries.Consensus.cut_as_branch),
   ("degree_budget", ``BlobQueries.Consensus.degree_budget),
   ("fan_test_iff", ``BlobQueries.Consensus.fan_test_iff),
   ("winner_spec", ``BlobQueries.Consensus.winner_spec),
   ("addLeaf_spec", ``BlobQueries.Consensus.addLeaf_spec),
   ("reconstruct_spec", ``BlobQueries.Consensus.reconstruct_spec),
   ("recover_network", ``BlobQueries.Network.recover_network),
   ("network_queries", ``BlobQueries.Network.network_queries),
   ("other_branch_stays", ``BlobQueries.Consensus.other_branch_stays),
   ("evalOracle_replay", ``BlobQueries.evalOracle_replay),
   ("oracle_failure_mass_le_product", ``BlobQueries.oracle_failure_mass_le_product),
   ("pair_cover_bound", ``BlobQueries.Consensus.pair_cover_bound),
   ("lower_network", ``BlobQueries.Network.Hard.lower_network),
   ("tournament_certificate", ``BlobQueries.tournament_certificate),
   ("responsive_of_cut", ``BlobQueries.responsive_of_cut),
   ("programTournament_execution", ``BlobQueries.programTournament_execution),
   ("compressed_test_iff", ``BlobQueries.compressed_test_iff),
   ("quartetSideTests_length", ``BlobQueries.quartetSideTests_length),
   ("quartetSideTests_valid", ``BlobQueries.quartetSideTests_valid),
   ("compressed_size_contraction", ``BlobQueries.compressed_size_contraction),
   ("compressed_localStep_sound", ``BlobQueries.compressed_localStep_sound),
   ("linear_search", ``BlobQueries.linear_search),
   ("counted_linear_search", ``BlobQueries.counted_linear_search),
   ("programExpansion_budget", ``BlobQueries.programExpansion_budget),
   ("ledger_conservation", ``BlobQueries.ledger_conservation),
   ("quadratic_reconstruction_budget", ``BlobQueries.quadratic_reconstruction_budget),
   ("reconstruction_potential", ``BlobQueries.reconstruction_potential),
   ("concrete_reconstruction_budget", ``BlobQueries.concrete_reconstruction_budget),
   ("pattern", ``BlobQueries.Consensus.pattern),
   ("four_point", ``BlobQueries.Consensus.four_point),
   ("exact_table", ``BlobQueries.Consensus.exact_table),
   ("thresholdCF_quarter_margin", ``BlobQueries.thresholdCF_quarter_margin),
   ("cf_program_replay", ``BlobQueries.cf_program_replay),
   ("limitProgram_queries", ``BlobQueries.limitProgram_queries),
   ("limitProgram_exact", ``BlobQueries.limitProgram_exact),
   ("limitProgram_error_on_reference_trace", ``BlobQueries.limitProgram_error_on_reference_trace),
   ("guard_bounds", ``BlobQueries.Consensus.guard_bounds),
   ("guard_exact", ``BlobQueries.Consensus.guard_exact),
   ("exactCF_tree", ``BlobQueries.Consensus.exactCF_tree),
   ("bounded_average_two_sided", ``BlobQueries.bounded_average_two_sided),
   ("cf_uniform_concentration", ``BlobQueries.cf_uniform_concentration),
   ("cf_reconstruction_failure_bound", ``BlobQueries.cf_reconstruction_failure_bound),
   ("cf_reconstruction_quadratic_failure_bound", ``BlobQueries.cf_reconstruction_quadratic_failure_bound),
   ("cf_capped_reconstruction_bound", ``BlobQueries.cf_capped_reconstruction_bound),
   ("sample_bound", ``BlobQueries.Consensus.sample_bound),
   ("empirical_tree", ``BlobQueries.Consensus.empirical_tree),
   ("empirical_network", ``BlobQueries.Network.empirical_network),
   ("consistent", ``BlobQueries.Consensus.consistent)]

meta def solutionResults : List Name :=
  [``BlobQueriesChallenge.barrier_of_meet,
   ``BlobQueriesChallenge.arms_meet,
   ``BlobQueriesChallenge.common_controls,
   ``BlobQueriesChallenge.controls_split,
   ``BlobQueriesChallenge.split_iff_common,
   ``BlobQueriesChallenge.cut_iff_anchors,
   ``BlobQueriesChallenge.branches_fan,
   ``BlobQueriesChallenge.cut_as_branch,
   ``BlobQueriesChallenge.degree_budget,
   ``BlobQueriesChallenge.fan_test_iff,
   ``BlobQueriesChallenge.winner_spec,
   ``BlobQueriesChallenge.addLeaf_spec,
   ``BlobQueriesChallenge.reconstruct_spec,
   ``BlobQueriesChallenge.recover_network,
   ``BlobQueriesChallenge.network_queries,
   ``BlobQueriesChallenge.other_branch_stays,
   ``BlobQueriesChallenge.evalOracle_replay,
   ``BlobQueriesChallenge.oracle_failure_mass_le_product,
   ``BlobQueriesChallenge.pair_cover_bound,
   ``BlobQueriesChallenge.lower_network,
   ``BlobQueriesChallenge.tournament_certificate,
   ``BlobQueriesChallenge.responsive_of_cut,
   ``BlobQueriesChallenge.programTournament_execution,
   ``BlobQueriesChallenge.compressed_test_iff,
   ``BlobQueriesChallenge.quartetSideTests_length,
   ``BlobQueriesChallenge.quartetSideTests_valid,
   ``BlobQueriesChallenge.compressed_size_contraction,
   ``BlobQueriesChallenge.compressed_localStep_sound,
   ``BlobQueriesChallenge.linear_search,
   ``BlobQueriesChallenge.counted_linear_search,
   ``BlobQueriesChallenge.programExpansion_budget,
   ``BlobQueriesChallenge.ledger_conservation,
   ``BlobQueriesChallenge.quadratic_reconstruction_budget,
   ``BlobQueriesChallenge.reconstruction_potential,
   ``BlobQueriesChallenge.concrete_reconstruction_budget,
   ``BlobQueriesChallenge.pattern,
   ``BlobQueriesChallenge.four_point,
   ``BlobQueriesChallenge.exact_table,
   ``BlobQueriesChallenge.thresholdCF_quarter_margin,
   ``BlobQueriesChallenge.cf_program_replay,
   ``BlobQueriesChallenge.limitProgram_queries,
   ``BlobQueriesChallenge.limitProgram_exact,
   ``BlobQueriesChallenge.limitProgram_error_on_reference_trace,
   ``BlobQueriesChallenge.guard_bounds,
   ``BlobQueriesChallenge.guard_exact,
   ``BlobQueriesChallenge.exactCF_tree,
   ``BlobQueriesChallenge.bounded_average_two_sided,
   ``BlobQueriesChallenge.cf_uniform_concentration,
   ``BlobQueriesChallenge.cf_reconstruction_failure_bound,
   ``BlobQueriesChallenge.cf_reconstruction_quadratic_failure_bound,
   ``BlobQueriesChallenge.cf_capped_reconstruction_bound,
   ``BlobQueriesChallenge.sample_bound,
   ``BlobQueriesChallenge.empirical_tree,
   ``BlobQueriesChallenge.empirical_network,
   ``BlobQueriesChallenge.consistent]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`BlobQueries).isPrefixOf m && m != `BlobQueries.Challenge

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
