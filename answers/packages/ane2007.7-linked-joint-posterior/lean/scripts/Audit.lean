module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all LinkedConcordance.Absorption
import all LinkedConcordance.Clock
import all LinkedConcordance.Defs
import all LinkedConcordance.Duration
import all LinkedConcordance.ErrorDefs
import all LinkedConcordance.Estimation
import all LinkedConcordance.Events
import all LinkedConcordance.ForestDefs
import all LinkedConcordance.Hazard
import all LinkedConcordance.Integration
import all LinkedConcordance.Likelihood
import all LinkedConcordance.ModelDefs
import all LinkedConcordance.Pair
import all LinkedConcordance.PairDefs
import all LinkedConcordance.Precision
import all LinkedConcordance.Process
import all LinkedConcordance.RateDefs
import all LinkedConcordance.Records
import all LinkedConcordance.Resolvent
import all LinkedConcordance.StateDefs
import all LinkedConcordance.States
import all LinkedConcordance.Support
import all LinkedConcordance.Systems
import all LinkedConcordance.Uniformization
import all LinkedConcordance.Walsh
import all LinkedConcordance.Solution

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
  [("valid_start", ``LinkedConcordance.valid_start),
   ("chromosome_bound", ``LinkedConcordance.chromosome_bound),
   ("valid_merge", ``LinkedConcordance.valid_merge),
   ("valid_split", ``LinkedConcordance.valid_split),
   ("valid_boundary", ``LinkedConcordance.valid_boundary),
   ("start_records", ``LinkedConcordance.start_records),
   ("boundary_records", ``LinkedConcordance.boundary_records),
   ("event_records", ``LinkedConcordance.event_records),
   ("terminal_tree", ``LinkedConcordance.terminal_tree),
   ("rank_transient", ``LinkedConcordance.rank_transient),
   ("solution_nonneg", ``LinkedConcordance.solution_nonneg),
   ("root_system_unique", ``LinkedConcordance.root_system_unique),
   ("root_remainder", ``LinkedConcordance.root_remainder),
   ("absorption_series", ``LinkedConcordance.absorption_series),
   ("parity_on_branches", ``LinkedConcordance.parity_on_branches),
   ("fair_char", ``LinkedConcordance.fair_char),
   ("mutation_char", ``LinkedConcordance.mutation_char),
   ("paired_mutation", ``LinkedConcordance.paired_mutation),
   ("full_mass", ``LinkedConcordance.full_mass),
   ("spectral_formula", ``LinkedConcordance.spectral_formula),
   ("transform_step", ``LinkedConcordance.transform_step),
   ("flow_mass", ``LinkedConcordance.flow_mass),
   ("finite_budget", ``LinkedConcordance.finite_budget),
   ("build_chain", ``LinkedConcordance.build_chain),
   ("build_epoch", ``LinkedConcordance.build_epoch),
   ("build_root", ``LinkedConcordance.build_root),
   ("marked_generator", ``LinkedConcordance.marked_generator),
   ("root_exit", ``LinkedConcordance.root_exit),
   ("root_nonneg", ``LinkedConcordance.root_nonneg),
   ("root_transform", ``LinkedConcordance.root_transform),
   ("root_mass", ``LinkedConcordance.root_mass),
   ("uniformization", ``LinkedConcordance.uniformization),
   ("poisson_factor", ``LinkedConcordance.poisson_factor),
   ("duration_action", ``LinkedConcordance.duration_action),
   ("epoch_integral", ``LinkedConcordance.epoch_integral),
   ("integrated_action", ``LinkedConcordance.integrated_action),
   ("epoch_transform", ``LinkedConcordance.epoch_transform),
   ("epoch_mass", ``LinkedConcordance.epoch_mass),
   ("joint_nonneg", ``LinkedConcordance.joint_nonneg),
   ("joint_mass", ``LinkedConcordance.joint_mass),
   ("topology_support", ``LinkedConcordance.topology_support),
   ("joint_coefficients", ``LinkedConcordance.joint_coefficients),
   ("walsh_orthogonal", ``LinkedConcordance.walsh_orthogonal),
   ("marked_fourier_inversion", ``LinkedConcordance.marked_fourier_inversion),
   ("posterior_inversion", ``LinkedConcordance.posterior_inversion),
   ("posterior_mass", ``LinkedConcordance.posterior_mass),
   ("joint_likelihood", ``LinkedConcordance.joint_likelihood),
   ("joint_posterior", ``LinkedConcordance.joint_posterior),
   ("canonical_split", ``LinkedConcordance.canonical_split),
   ("concordance_mean", ``LinkedConcordance.concordance_mean),
   ("bayes_mean", ``LinkedConcordance.bayes_mean),
   ("bayes_mode", ``LinkedConcordance.bayes_mode),
   ("epoch_truncation", ``LinkedConcordance.epoch_truncation),
   ("root_range", ``LinkedConcordance.root_range),
   ("score_error", ``LinkedConcordance.score_error),
   ("mask_count", ``LinkedConcordance.mask_count),
   ("inversion_error", ``LinkedConcordance.inversion_error),
   ("posterior_interval", ``LinkedConcordance.posterior_interval),
   ("initial_labels", ``LinkedConcordance.initial_labels),
   ("boundary_labels", ``LinkedConcordance.boundary_labels),
   ("event_labels", ``LinkedConcordance.event_labels),
   ("joined_persists", ``LinkedConcordance.joined_persists),
   ("pair_rate", ``LinkedConcordance.pair_rate),
   ("constant_hazard", ``LinkedConcordance.constant_hazard),
   ("pair_survival", ``LinkedConcordance.pair_survival),
   ("clock_law", ``LinkedConcordance.clock_law),
   ("clock_moment_integral", ``LinkedConcordance.clock_moment_integral),
   ("clock_moment_order", ``LinkedConcordance.clock_moment_order),
   ("recover_date", ``LinkedConcordance.recover_date),
   ("threshold_clade", ``LinkedConcordance.threshold_clade)]

meta def solutionResults : List Name :=
  [``LinkedConcordanceChallenge.valid_start,
   ``LinkedConcordanceChallenge.chromosome_bound,
   ``LinkedConcordanceChallenge.valid_merge,
   ``LinkedConcordanceChallenge.valid_split,
   ``LinkedConcordanceChallenge.valid_boundary,
   ``LinkedConcordanceChallenge.start_records,
   ``LinkedConcordanceChallenge.boundary_records,
   ``LinkedConcordanceChallenge.event_records,
   ``LinkedConcordanceChallenge.terminal_tree,
   ``LinkedConcordanceChallenge.rank_transient,
   ``LinkedConcordanceChallenge.solution_nonneg,
   ``LinkedConcordanceChallenge.root_system_unique,
   ``LinkedConcordanceChallenge.root_remainder,
   ``LinkedConcordanceChallenge.absorption_series,
   ``LinkedConcordanceChallenge.parity_on_branches,
   ``LinkedConcordanceChallenge.fair_char,
   ``LinkedConcordanceChallenge.mutation_char,
   ``LinkedConcordanceChallenge.paired_mutation,
   ``LinkedConcordanceChallenge.full_mass,
   ``LinkedConcordanceChallenge.spectral_formula,
   ``LinkedConcordanceChallenge.transform_step,
   ``LinkedConcordanceChallenge.flow_mass,
   ``LinkedConcordanceChallenge.finite_budget,
   ``LinkedConcordanceChallenge.build_chain,
   ``LinkedConcordanceChallenge.build_epoch,
   ``LinkedConcordanceChallenge.build_root,
   ``LinkedConcordanceChallenge.marked_generator,
   ``LinkedConcordanceChallenge.root_exit,
   ``LinkedConcordanceChallenge.root_nonneg,
   ``LinkedConcordanceChallenge.root_transform,
   ``LinkedConcordanceChallenge.root_mass,
   ``LinkedConcordanceChallenge.uniformization,
   ``LinkedConcordanceChallenge.poisson_factor,
   ``LinkedConcordanceChallenge.duration_action,
   ``LinkedConcordanceChallenge.epoch_integral,
   ``LinkedConcordanceChallenge.integrated_action,
   ``LinkedConcordanceChallenge.epoch_transform,
   ``LinkedConcordanceChallenge.epoch_mass,
   ``LinkedConcordanceChallenge.joint_nonneg,
   ``LinkedConcordanceChallenge.joint_mass,
   ``LinkedConcordanceChallenge.topology_support,
   ``LinkedConcordanceChallenge.joint_coefficients,
   ``LinkedConcordanceChallenge.walsh_orthogonal,
   ``LinkedConcordanceChallenge.marked_fourier_inversion,
   ``LinkedConcordanceChallenge.posterior_inversion,
   ``LinkedConcordanceChallenge.posterior_mass,
   ``LinkedConcordanceChallenge.joint_likelihood,
   ``LinkedConcordanceChallenge.joint_posterior,
   ``LinkedConcordanceChallenge.canonical_split,
   ``LinkedConcordanceChallenge.concordance_mean,
   ``LinkedConcordanceChallenge.bayes_mean,
   ``LinkedConcordanceChallenge.bayes_mode,
   ``LinkedConcordanceChallenge.epoch_truncation,
   ``LinkedConcordanceChallenge.root_range,
   ``LinkedConcordanceChallenge.score_error,
   ``LinkedConcordanceChallenge.mask_count,
   ``LinkedConcordanceChallenge.inversion_error,
   ``LinkedConcordanceChallenge.posterior_interval,
   ``LinkedConcordanceChallenge.initial_labels,
   ``LinkedConcordanceChallenge.boundary_labels,
   ``LinkedConcordanceChallenge.event_labels,
   ``LinkedConcordanceChallenge.joined_persists,
   ``LinkedConcordanceChallenge.pair_rate,
   ``LinkedConcordanceChallenge.constant_hazard,
   ``LinkedConcordanceChallenge.pair_survival,
   ``LinkedConcordanceChallenge.clock_law,
   ``LinkedConcordanceChallenge.clock_moment_integral,
   ``LinkedConcordanceChallenge.clock_moment_order,
   ``LinkedConcordanceChallenge.recover_date,
   ``LinkedConcordanceChallenge.threshold_clade]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`LinkedConcordance).isPrefixOf m && m != `LinkedConcordance.Challenge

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
