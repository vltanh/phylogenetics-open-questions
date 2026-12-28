module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all AnomalyScore.Algebra
import all AnomalyScore.Cluster
import all AnomalyScore.Coalescent
import all AnomalyScore.Defs
import all AnomalyScore.EventDefs
import all AnomalyScore.Exact
import all AnomalyScore.Global
import all AnomalyScore.Graft
import all AnomalyScore.Integer
import all AnomalyScore.IntegerDefs
import all AnomalyScore.Main
import all AnomalyScore.Margin
import all AnomalyScore.Metric
import all AnomalyScore.ObjectiveDefs
import all AnomalyScore.Optimal
import all AnomalyScore.Penalty
import all AnomalyScore.Pipeline
import all AnomalyScore.RiskDefs
import all AnomalyScore.Robust
import all AnomalyScore.Sampling
import all AnomalyScore.Signal
import all AnomalyScore.Start
import all AnomalyScore.StartDefs
import all AnomalyScore.Tail
import all AnomalyScore.Voting
import all AnomalyScore.Solution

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
  [("centered_square_gap", ``AnomalyScore.centered_square_gap),
   ("centered_square_universal", ``AnomalyScore.centered_square_universal),
   ("quadratic_characterization", ``AnomalyScore.quadratic_characterization),
   ("winning_sides", ``AnomalyScore.winning_sides),
   ("winning_iff", ``AnomalyScore.winning_iff),
   ("strict_cut", ``AnomalyScore.strict_cut),
   ("induced_winner", ``AnomalyScore.induced_winner),
   ("candidate_eq", ``AnomalyScore.candidate_eq),
   ("mem_clusters", ``AnomalyScore.mem_clusters),
   ("clusters_tree", ``AnomalyScore.clusters_tree),
   ("scan_tree", ``AnomalyScore.scan_tree),
   ("scan_resolves", ``AnomalyScore.scan_resolves),
   ("start_resolves", ``AnomalyScore.start_resolves),
   ("binary_extension", ``AnomalyScore.binary_extension),
   ("count_start_eq", ``AnomalyScore.count_start_eq),
   ("exact_scan", ``AnomalyScore.exact_scan),
   ("fit_eq", ``AnomalyScore.fit_eq),
   ("graft_isTreeMetric", ``AnomalyScore.graft_isTreeMetric),
   ("graft_sum_identity", ``AnomalyScore.graft_sum_identity),
   ("exists_graft_ge_gain", ``AnomalyScore.exists_graft_ge_gain),
   ("optimizer_contains_bridge", ``AnomalyScore.optimizer_contains_bridge),
   ("approximate_optimizer_deficit", ``AnomalyScore.approximate_optimizer_deficit),
   ("first_hit_completion", ``AnomalyScore.first_hit_completion),
   ("exists_optimal", ``AnomalyScore.exists_optimal),
   ("square_optimal", ``AnomalyScore.square_optimal),
   ("discount_invariant", ``AnomalyScore.discount_invariant),
   ("discount_score", ``AnomalyScore.discount_score),
   ("penalty", ``AnomalyScore.penalty),
   ("support_error", ``AnomalyScore.support_error),
   ("near_resolves", ``AnomalyScore.near_resolves),
   ("centered_square_lipschitz", ``AnomalyScore.centered_square_lipschitz),
   ("unbiased_integer_identity", ``AnomalyScore.unbiased_integer_identity),
   ("unbiased_plugin_difference", ``AnomalyScore.unbiased_plugin_difference),
   ("ordered_pair_count_identity", ``AnomalyScore.ordered_pair_count_identity),
   ("independent_pair_kernel", ``AnomalyScore.independent_pair_kernel),
   ("unbiased_error", ``AnomalyScore.unbiased_error),
   ("one_sided_iid", ``AnomalyScore.one_sided_iid),
   ("crossing_tail", ``AnomalyScore.crossing_tail),
   ("stable_start", ``AnomalyScore.stable_start),
   ("plugin_normalized", ``AnomalyScore.plugin_normalized),
   ("risk_estimate", ``AnomalyScore.risk_estimate),
   ("empirical_bound", ``AnomalyScore.empirical_bound),
   ("start_consistency", ``AnomalyScore.start_consistency),
   ("all_coordinates", ``AnomalyScore.all_coordinates),
   ("global_bound", ``AnomalyScore.global_bound),
   ("all_starts", ``AnomalyScore.all_starts),
   ("tests_consistency", ``AnomalyScore.tests_consistency),
   ("scan_pipeline", ``AnomalyScore.scan_pipeline),
   ("pipeline", ``AnomalyScore.pipeline),
   ("pointwise", ``AnomalyScore.pointwise),
   ("generic_pipeline", ``AnomalyScore.generic_pipeline),
   ("infer_network", ``AnomalyScore.infer_network)]

meta def solutionResults : List Name :=
  [``AnomalyScoreChallenge.centered_square_gap,
   ``AnomalyScoreChallenge.centered_square_universal,
   ``AnomalyScoreChallenge.quadratic_characterization,
   ``AnomalyScoreChallenge.winning_sides,
   ``AnomalyScoreChallenge.winning_iff,
   ``AnomalyScoreChallenge.strict_cut,
   ``AnomalyScoreChallenge.induced_winner,
   ``AnomalyScoreChallenge.candidate_eq,
   ``AnomalyScoreChallenge.mem_clusters,
   ``AnomalyScoreChallenge.clusters_tree,
   ``AnomalyScoreChallenge.scan_tree,
   ``AnomalyScoreChallenge.scan_resolves,
   ``AnomalyScoreChallenge.start_resolves,
   ``AnomalyScoreChallenge.binary_extension,
   ``AnomalyScoreChallenge.count_start_eq,
   ``AnomalyScoreChallenge.exact_scan,
   ``AnomalyScoreChallenge.fit_eq,
   ``AnomalyScoreChallenge.graft_isTreeMetric,
   ``AnomalyScoreChallenge.graft_sum_identity,
   ``AnomalyScoreChallenge.exists_graft_ge_gain,
   ``AnomalyScoreChallenge.optimizer_contains_bridge,
   ``AnomalyScoreChallenge.approximate_optimizer_deficit,
   ``AnomalyScoreChallenge.first_hit_completion,
   ``AnomalyScoreChallenge.exists_optimal,
   ``AnomalyScoreChallenge.square_optimal,
   ``AnomalyScoreChallenge.discount_invariant,
   ``AnomalyScoreChallenge.discount_score,
   ``AnomalyScoreChallenge.penalty,
   ``AnomalyScoreChallenge.support_error,
   ``AnomalyScoreChallenge.near_resolves,
   ``AnomalyScoreChallenge.centered_square_lipschitz,
   ``AnomalyScoreChallenge.unbiased_integer_identity,
   ``AnomalyScoreChallenge.unbiased_plugin_difference,
   ``AnomalyScoreChallenge.ordered_pair_count_identity,
   ``AnomalyScoreChallenge.independent_pair_kernel,
   ``AnomalyScoreChallenge.unbiased_error,
   ``AnomalyScoreChallenge.one_sided_iid,
   ``AnomalyScoreChallenge.crossing_tail,
   ``AnomalyScoreChallenge.stable_start,
   ``AnomalyScoreChallenge.plugin_normalized,
   ``AnomalyScoreChallenge.risk_estimate,
   ``AnomalyScoreChallenge.empirical_bound,
   ``AnomalyScoreChallenge.start_consistency,
   ``AnomalyScoreChallenge.all_coordinates,
   ``AnomalyScoreChallenge.global_bound,
   ``AnomalyScoreChallenge.all_starts,
   ``AnomalyScoreChallenge.tests_consistency,
   ``AnomalyScoreChallenge.scan_pipeline,
   ``AnomalyScoreChallenge.pipeline,
   ``AnomalyScoreChallenge.pointwise,
   ``AnomalyScoreChallenge.generic_pipeline,
   ``AnomalyScoreChallenge.infer_network]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`AnomalyScore).isPrefixOf m && m != `AnomalyScore.Challenge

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
