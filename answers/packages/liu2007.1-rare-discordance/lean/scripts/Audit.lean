module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all RareDiscordance.BetaMoments
import all RareDiscordance.BranchEquation
import all RareDiscordance.Channels
import all RareDiscordance.CladeDefs
import all RareDiscordance.ClockDefs
import all RareDiscordance.ClockLayers
import all RareDiscordance.Concentration
import all RareDiscordance.Contamination
import all RareDiscordance.ContinuousDefs
import all RareDiscordance.CountDefs
import all RareDiscordance.Counting
import all RareDiscordance.Hierarchies
import all RareDiscordance.Integration
import all RareDiscordance.LawDefs
import all RareDiscordance.MechanismDefs
import all RareDiscordance.Mechanisms
import all RareDiscordance.ModelDefs
import all RareDiscordance.Posterior
import all RareDiscordance.PosteriorDefs
import all RareDiscordance.Predictive
import all RareDiscordance.Projection
import all RareDiscordance.Results
import all RareDiscordance.ScoreEvolution
import all RareDiscordance.Tests
import all RareDiscordance.Triples
import all RareDiscordance.Truncation
import all RareDiscordance.Solution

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
  [("blend_law", ``RareDiscordance.blend_law),
   ("pooled_laws", ``RareDiscordance.pooled_laws),
   ("mechanism_law", ``RareDiscordance.mechanism_law),
   ("mechanism_alias", ``RareDiscordance.mechanism_alias),
   ("mechanism_identifiability", ``RareDiscordance.mechanism_identifiability),
   ("kingman_falls", ``RareDiscordance.kingman_falls),
   ("layer_law", ``RareDiscordance.layer_law),
   ("branch_law", ``RareDiscordance.branch_law),
   ("branch_endpoints", ``RareDiscordance.branch_endpoints),
   ("branch_forward", ``RareDiscordance.branch_forward),
   ("branch_unique", ``RareDiscordance.branch_unique),
   ("branch_mode", ``RareDiscordance.branch_mode),
   ("terminal_conservation", ``RareDiscordance.terminal_conservation),
   ("phase_projection", ``RareDiscordance.phase_projection),
   ("beta_integral", ``RareDiscordance.beta_integral),
   ("beta_product", ``RareDiscordance.beta_product),
   ("dirichlet_split", ``RareDiscordance.dirichlet_split),
   ("predictive_update", ``RareDiscordance.predictive_update),
   ("predictive_mass", ``RareDiscordance.predictive_mass),
   ("integrated_propagate", ``RareDiscordance.integrated_propagate),
   ("propagate_assignments", ``RareDiscordance.propagate_assignments),
   ("count_update_expansion", ``RareDiscordance.count_update_expansion),
   ("integrated_count_expansion", ``RareDiscordance.integrated_count_expansion),
   ("full_evidence", ``RareDiscordance.full_evidence),
   ("marker_posterior", ``RareDiscordance.marker_posterior),
   ("posterior_count", ``RareDiscordance.posterior_count),
   ("count_binomial", ``RareDiscordance.count_binomial),
   ("prior_tail", ``RareDiscordance.prior_tail),
   ("binomial_truncation", ``RareDiscordance.binomial_truncation),
   ("dominance", ``RareDiscordance.dominance),
   ("mixture_dominance", ``RareDiscordance.mixture_dominance),
   ("cutoff_exists", ``RareDiscordance.cutoff_exists),
   ("least_mass", ``RareDiscordance.least_mass),
   ("least_affected_mass", ``RareDiscordance.least_affected_mass),
   ("event_bound", ``RareDiscordance.event_bound),
   ("attaining_side", ``RareDiscordance.attaining_side),
   ("intersection", ``RareDiscordance.intersection),
   ("overlap_threshold", ``RareDiscordance.overlap_threshold),
   ("robust_gap", ``RareDiscordance.robust_gap),
   ("event_separation", ``RareDiscordance.event_separation),
   ("normalized_law", ``RareDiscordance.normalized_law),
   ("posterior_bounds", ``RareDiscordance.posterior_bounds),
   ("posterior_distance", ``RareDiscordance.posterior_distance),
   ("channel_mass", ``RareDiscordance.channel_mass),
   ("channel_mean", ``RareDiscordance.channel_mean),
   ("channel_event", ``RareDiscordance.channel_event),
   ("inverse_gap", ``RareDiscordance.inverse_gap),
   ("observable_overlap", ``RareDiscordance.observable_overlap),
   ("clade_characterization", ``RareDiscordance.clade_characterization),
   ("hierarchy_separation", ``RareDiscordance.hierarchy_separation),
   ("restricted_distance", ``RareDiscordance.restricted_distance),
   ("common_component", ``RareDiscordance.common_component),
   ("triple_distance", ``RareDiscordance.triple_distance),
   ("triple_minimum_distance", ``RareDiscordance.triple_minimum_distance),
   ("topology_separation", ``RareDiscordance.topology_separation),
   ("uniform_recovery", ``RareDiscordance.uniform_recovery),
   ("sharp_threshold", ``RareDiscordance.sharp_threshold),
   ("lower_deviation", ``RareDiscordance.lower_deviation),
   ("simultaneous", ``RareDiscordance.simultaneous),
   ("calibrated_radius", ``RareDiscordance.calibrated_radius),
   ("adequacy", ``RareDiscordance.adequacy),
   ("pairwise_error", ``RareDiscordance.pairwise_error),
   ("triple_margin", ``RareDiscordance.triple_margin),
   ("triple_recovery", ``RareDiscordance.triple_recovery)]

meta def solutionResults : List Name :=
  [``RareDiscordanceChallenge.blend_law,
   ``RareDiscordanceChallenge.pooled_laws,
   ``RareDiscordanceChallenge.mechanism_law,
   ``RareDiscordanceChallenge.mechanism_alias,
   ``RareDiscordanceChallenge.mechanism_identifiability,
   ``RareDiscordanceChallenge.kingman_falls,
   ``RareDiscordanceChallenge.layer_law,
   ``RareDiscordanceChallenge.branch_law,
   ``RareDiscordanceChallenge.branch_endpoints,
   ``RareDiscordanceChallenge.branch_forward,
   ``RareDiscordanceChallenge.branch_unique,
   ``RareDiscordanceChallenge.branch_mode,
   ``RareDiscordanceChallenge.terminal_conservation,
   ``RareDiscordanceChallenge.phase_projection,
   ``RareDiscordanceChallenge.beta_integral,
   ``RareDiscordanceChallenge.beta_product,
   ``RareDiscordanceChallenge.dirichlet_split,
   ``RareDiscordanceChallenge.predictive_update,
   ``RareDiscordanceChallenge.predictive_mass,
   ``RareDiscordanceChallenge.integrated_propagate,
   ``RareDiscordanceChallenge.propagate_assignments,
   ``RareDiscordanceChallenge.count_update_expansion,
   ``RareDiscordanceChallenge.integrated_count_expansion,
   ``RareDiscordanceChallenge.full_evidence,
   ``RareDiscordanceChallenge.marker_posterior,
   ``RareDiscordanceChallenge.posterior_count,
   ``RareDiscordanceChallenge.count_binomial,
   ``RareDiscordanceChallenge.prior_tail,
   ``RareDiscordanceChallenge.binomial_truncation,
   ``RareDiscordanceChallenge.dominance,
   ``RareDiscordanceChallenge.mixture_dominance,
   ``RareDiscordanceChallenge.cutoff_exists,
   ``RareDiscordanceChallenge.least_mass,
   ``RareDiscordanceChallenge.least_affected_mass,
   ``RareDiscordanceChallenge.event_bound,
   ``RareDiscordanceChallenge.attaining_side,
   ``RareDiscordanceChallenge.intersection,
   ``RareDiscordanceChallenge.overlap_threshold,
   ``RareDiscordanceChallenge.robust_gap,
   ``RareDiscordanceChallenge.event_separation,
   ``RareDiscordanceChallenge.normalized_law,
   ``RareDiscordanceChallenge.posterior_bounds,
   ``RareDiscordanceChallenge.posterior_distance,
   ``RareDiscordanceChallenge.channel_mass,
   ``RareDiscordanceChallenge.channel_mean,
   ``RareDiscordanceChallenge.channel_event,
   ``RareDiscordanceChallenge.inverse_gap,
   ``RareDiscordanceChallenge.observable_overlap,
   ``RareDiscordanceChallenge.clade_characterization,
   ``RareDiscordanceChallenge.hierarchy_separation,
   ``RareDiscordanceChallenge.restricted_distance,
   ``RareDiscordanceChallenge.common_component,
   ``RareDiscordanceChallenge.triple_distance,
   ``RareDiscordanceChallenge.triple_minimum_distance,
   ``RareDiscordanceChallenge.topology_separation,
   ``RareDiscordanceChallenge.uniform_recovery,
   ``RareDiscordanceChallenge.sharp_threshold,
   ``RareDiscordanceChallenge.lower_deviation,
   ``RareDiscordanceChallenge.simultaneous,
   ``RareDiscordanceChallenge.calibrated_radius,
   ``RareDiscordanceChallenge.adequacy,
   ``RareDiscordanceChallenge.pairwise_error,
   ``RareDiscordanceChallenge.triple_margin,
   ``RareDiscordanceChallenge.triple_recovery]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`RareDiscordance).isPrefixOf m && m != `RareDiscordance.Challenge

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
