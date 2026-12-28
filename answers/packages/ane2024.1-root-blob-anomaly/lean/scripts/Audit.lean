module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all RootBlob.Certificates
import all RootBlob.ClockCapacity
import all RootBlob.ClockMixture
import all RootBlob.ClockMixtureDefs
import all RootBlob.CoalescentClockDefs
import all RootBlob.CoalescentDefs
import all RootBlob.CoalescentDynamics
import all RootBlob.CoalescentRestriction
import all RootBlob.Defs
import all RootBlob.GenealogyDefs
import all RootBlob.GenealogyModel
import all RootBlob.Mixture
import all RootBlob.ParentalRouting
import all RootBlob.Peel
import all RootBlob.PeelDefs
import all RootBlob.ProcessDefs
import all RootBlob.ProcessEdge
import all RootBlob.ProcessFunnel
import all RootBlob.ProcessMove
import all RootBlob.ProcessNetwork
import all RootBlob.ProcessPlan
import all RootBlob.ProcessRaw
import all RootBlob.ProcessSignal
import all RootBlob.ProcessStar
import all RootBlob.ProcessWait
import all RootBlob.QuartetAverage
import all RootBlob.RoutingDefs
import all RootBlob.Sampling
import all RootBlob.Star
import all RootBlob.StarDefs
import all RootBlob.TreeDefs
import all RootBlob.TreeLaws
import all RootBlob.TreePSD
import all RootBlob.Solution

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
  [("route_preserves_good", ``RootBlob.Process.Good.route),
   ("resolve_estimates", ``RootBlob.Process.resolve_estimates),
   ("wait_preserves_good", ``RootBlob.Process.Good.wait),
   ("good", ``RootBlob.Process.Plan.good),
   ("quartet_energy_identity", ``RootBlob.quartet_energy_identity),
   ("separation", ``RootBlob.Process.Plan.separation),
   ("equality_criterion", ``RootBlob.Process.Plan.equality_criterion),
   ("first_eq_wait", ``RootBlob.Process.first_eq_wait),
   ("raw_eq", ``RootBlob.Process.Network.raw_eq),
   ("integrable_contrast", ``RootBlob.Process.Network.integrable_contrast),
   ("matching_bounds", ``RootBlob.Process.Network.matching_bounds),
   ("matching_interval", ``RootBlob.Process.Network.matching_interval),
   ("matching_criterion", ``RootBlob.Process.Network.matching_criterion),
   ("discordant", ``RootBlob.Process.Network.discordant),
   ("switching_criterion", ``RootBlob.Process.Network.switching_criterion),
   ("stemmed_bounds", ``RootBlob.Process.Network.stemmed_bounds),
   ("effective_bounds", ``RootBlob.Process.Network.effective_bounds),
   ("effective_stemmed", ``RootBlob.Process.Network.effective_stemmed),
   ("decomposition", ``RootBlob.Process.Peel.decomposition),
   ("positive_iff", ``RootBlob.Process.Peel.positive_iff),
   ("missing_minimal", ``RootBlob.Process.Peel.missing_minimal),
   ("anomaly_requires_cycle", ``RootBlob.Process.Reductions.anomaly_requires_cycle),
   ("funnel", ``RootBlob.Process.Plan.funnel),
   ("allocationCF_eq_starCF", ``RootBlob.allocationCF_eq_starCF),
   ("star_allocation", ``RootBlob.Process.star_allocation),
   ("funnel_star", ``RootBlob.Process.funnel_star),
   ("certificate_identity", ``RootBlob.certificate_identity),
   ("allocationCF_nonanomalous", ``RootBlob.allocationCF_nonanomalous),
   ("starCF_lower_bound", ``RootBlob.starCF_lower_bound),
   ("starCF_strict", ``RootBlob.starCF_strict),
   ("identical_exits", ``RootBlob.identical_exits),
   ("mixture_nonanomalous", ``RootBlob.mixture_nonanomalous),
   ("coupling_monotone", ``RootBlob.coupling_monotone),
   ("single_edge_average", ``RootBlob.Process.single_edge_average),
   ("quartet_laws", ``RootBlob.BinaryTree.quartet_laws),
   ("quartet_psd", ``RootBlob.BinaryTree.quartet_psd),
   ("quartet_slice_positive", ``RootBlob.quartet_slice_positive),
   ("quartet_energy", ``RootBlob.quartet_energy),
   ("paired_sampling_bound", ``RootBlob.paired_sampling_bound),
   ("paired_sampling", ``RootBlob.paired_sampling),
   ("finite_sampling_identity", ``RootBlob.finite_sampling_identity),
   ("projective_finite_bound", ``RootBlob.projective_finite_bound),
   ("two_population_matching_bound", ``RootBlob.two_population_matching_bound),
   ("genealogy_stem_bound", ``RootBlob.genealogy_stem_bound),
   ("genealogy_stem_strict", ``RootBlob.genealogy_stem_strict),
   ("matching_dominates_equal_alternatives", ``RootBlob.matching_dominates_equal_alternatives),
   ("pair_clock_restriction", ``RootBlob.pair_clock_restriction),
   ("conditional_parental_routing", ``RootBlob.conditional_parental_routing),
   ("finite_latent_parental_routing", ``RootBlob.finite_latent_parental_routing),
   ("finite_clock_histories", ``RootBlob.finite_clock_histories),
   ("clockProbability_pruning", ``RootBlob.Coalescent.clockProbability_pruning),
   ("clockProbability_le_one", ``RootBlob.Coalescent.clockProbability_le_one),
   ("finite_clock_probability_pruning", ``RootBlob.finite_clock_probability_pruning),
   ("poissonClockWeight_hasSum", ``RootBlob.Coalescent.poissonClockWeight_hasSum),
   ("poisson_clock_weights", ``RootBlob.poisson_clock_weights),
   ("poissonClockProbability_summable", ``RootBlob.Coalescent.poissonClockProbability_summable),
   ("poisson_clock_probability", ``RootBlob.poisson_clock_probability),
   ("poissonClockProbability_pruning", ``RootBlob.Coalescent.poissonClockProbability_pruning),
   ("poisson_clock_pruning", ``RootBlob.poisson_clock_pruning),
   ("capacity_independent", ``RootBlob.Coalescent.capacity_independent),
   ("poisson_pruning_any_capacity", ``RootBlob.Coalescent.poisson_pruning_any_capacity)]

meta def solutionResults : List Name :=
  [``RootBlobChallenge.route_preserves_good,
   ``RootBlobChallenge.resolve_estimates,
   ``RootBlobChallenge.wait_preserves_good,
   ``RootBlobChallenge.good,
   ``RootBlobChallenge.quartet_energy_identity,
   ``RootBlobChallenge.separation,
   ``RootBlobChallenge.equality_criterion,
   ``RootBlobChallenge.first_eq_wait,
   ``RootBlobChallenge.raw_eq,
   ``RootBlobChallenge.integrable_contrast,
   ``RootBlobChallenge.matching_bounds,
   ``RootBlobChallenge.matching_interval,
   ``RootBlobChallenge.matching_criterion,
   ``RootBlobChallenge.discordant,
   ``RootBlobChallenge.switching_criterion,
   ``RootBlobChallenge.stemmed_bounds,
   ``RootBlobChallenge.effective_bounds,
   ``RootBlobChallenge.effective_stemmed,
   ``RootBlobChallenge.decomposition,
   ``RootBlobChallenge.positive_iff,
   ``RootBlobChallenge.missing_minimal,
   ``RootBlobChallenge.anomaly_requires_cycle,
   ``RootBlobChallenge.funnel,
   ``RootBlobChallenge.allocationCF_eq_starCF,
   ``RootBlobChallenge.star_allocation,
   ``RootBlobChallenge.funnel_star,
   ``RootBlobChallenge.certificate_identity,
   ``RootBlobChallenge.allocationCF_nonanomalous,
   ``RootBlobChallenge.starCF_lower_bound,
   ``RootBlobChallenge.starCF_strict,
   ``RootBlobChallenge.identical_exits,
   ``RootBlobChallenge.mixture_nonanomalous,
   ``RootBlobChallenge.coupling_monotone,
   ``RootBlobChallenge.single_edge_average,
   ``RootBlobChallenge.quartet_laws,
   ``RootBlobChallenge.quartet_psd,
   ``RootBlobChallenge.quartet_slice_positive,
   ``RootBlobChallenge.quartet_energy,
   ``RootBlobChallenge.paired_sampling_bound,
   ``RootBlobChallenge.paired_sampling,
   ``RootBlobChallenge.finite_sampling_identity,
   ``RootBlobChallenge.projective_finite_bound,
   ``RootBlobChallenge.two_population_matching_bound,
   ``RootBlobChallenge.genealogy_stem_bound,
   ``RootBlobChallenge.genealogy_stem_strict,
   ``RootBlobChallenge.matching_dominates_equal_alternatives,
   ``RootBlobChallenge.pair_clock_restriction,
   ``RootBlobChallenge.conditional_parental_routing,
   ``RootBlobChallenge.finite_latent_parental_routing,
   ``RootBlobChallenge.finite_clock_histories,
   ``RootBlobChallenge.clockProbability_pruning,
   ``RootBlobChallenge.clockProbability_le_one,
   ``RootBlobChallenge.finite_clock_probability_pruning,
   ``RootBlobChallenge.poissonClockWeight_hasSum,
   ``RootBlobChallenge.poisson_clock_weights,
   ``RootBlobChallenge.poissonClockProbability_summable,
   ``RootBlobChallenge.poisson_clock_probability,
   ``RootBlobChallenge.poissonClockProbability_pruning,
   ``RootBlobChallenge.poisson_clock_pruning,
   ``RootBlobChallenge.capacity_independent,
   ``RootBlobChallenge.poisson_pruning_any_capacity]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`RootBlob).isPrefixOf m && m != `RootBlob.Challenge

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
