module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SweepTracts.Alive
import all SweepTracts.Average
import all SweepTracts.Blocks
import all SweepTracts.Bounds
import all SweepTracts.Branch
import all SweepTracts.Budget
import all SweepTracts.Change
import all SweepTracts.Comparison
import all SweepTracts.CountDefs
import all SweepTracts.CountMixture
import all SweepTracts.Covariance
import all SweepTracts.Crossing
import all SweepTracts.Cylinder
import all SweepTracts.Defs
import all SweepTracts.Edges
import all SweepTracts.Energy
import all SweepTracts.Entrance
import all SweepTracts.Evolution
import all SweepTracts.First
import all SweepTracts.Fixation
import all SweepTracts.Flow
import all SweepTracts.Gain
import all SweepTracts.Generation
import all SweepTracts.Grid
import all SweepTracts.GridDefs
import all SweepTracts.Growth
import all SweepTracts.GrowthDefs
import all SweepTracts.Hold
import all SweepTracts.Ignore
import all SweepTracts.Independent
import all SweepTracts.Infinite
import all SweepTracts.Killed
import all SweepTracts.Local
import all SweepTracts.LogOdds
import all SweepTracts.Lumping
import all SweepTracts.Main
import all SweepTracts.Marker
import all SweepTracts.Merit
import all SweepTracts.Mixture
import all SweepTracts.MosaicDefs
import all SweepTracts.Neutral
import all SweepTracts.NeutralDefs
import all SweepTracts.NeutralWidth
import all SweepTracts.Offspring
import all SweepTracts.Overlay
import all SweepTracts.OverlayDefs
import all SweepTracts.PedigreeDefs
import all SweepTracts.Profile
import all SweepTracts.RapidDefs
import all SweepTracts.Rates
import all SweepTracts.Refresh
import all SweepTracts.Reversal
import all SweepTracts.Root
import all SweepTracts.RowPairs
import all SweepTracts.Rows
import all SweepTracts.Scales
import all SweepTracts.SelectionDefs
import all SweepTracts.SelectionOdds
import all SweepTracts.SmallDefs
import all SweepTracts.SmallReach
import all SweepTracts.Spectral
import all SweepTracts.Splice
import all SweepTracts.Stopping
import all SweepTracts.SweepWidth
import all SweepTracts.Swept
import all SweepTracts.Tags
import all SweepTracts.Threshold
import all SweepTracts.ThresholdDefs
import all SweepTracts.Tie
import all SweepTracts.Trace
import all SweepTracts.TreeCovariance
import all SweepTracts.TreeDefs
import all SweepTracts.TreeMean
import all SweepTracts.Triangle
import all SweepTracts.Upper
import all SweepTracts.Visits
import all SweepTracts.Solution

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
  [("jump_reversible", ``SweepTracts.jump_reversible),
   ("reset_mass", ``SweepTracts.reset_mass),
   ("reset_reversible", ``SweepTracts.reset_reversible),
   ("joint_splice", ``SweepTracts.joint_splice),
   ("reset_expansion", ``SweepTracts.reset_expansion),
   ("level_eigenvalue", ``SweepTracts.level_eigenvalue),
   ("profile_polynomial", ``SweepTracts.profile_polynomial),
   ("first_threshold", ``SweepTracts.first_threshold),
   ("conditional_profile", ``SweepTracts.conditional_profile),
   ("covariance_series", ``SweepTracts.covariance_series),
   ("neutral_threshold", ``SweepTracts.neutral_threshold),
   ("first_refresh", ``SweepTracts.first_refresh),
   ("killed_unique", ``SweepTracts.killed_unique),
   ("escape_from_mean", ``SweepTracts.escape_from_mean),
   ("refresh_integral", ``SweepTracts.refresh_integral),
   ("two_sides", ``SweepTracts.two_sides),
   ("energy_formula", ``SweepTracts.energy_formula),
   ("neutral_energy_bound", ``SweepTracts.neutral_energy_bound),
   ("poisson", ``SweepTracts.poisson),
   ("integrated_covariance", ``SweepTracts.integrated_covariance),
   ("pair_mean", ``SweepTracts.pair_mean),
   ("triple_mean", ``SweepTracts.triple_mean),
   ("linked_pairs", ``SweepTracts.linked_pairs),
   ("edge_overlap", ``SweepTracts.edge_overlap),
   ("increment_bound", ``SweepTracts.increment_bound),
   ("overlap_bound", ``SweepTracts.overlap_bound),
   ("triplet_split", ``SweepTracts.triplet_split),
   ("change_product", ``SweepTracts.change_product),
   ("change_bound", ``SweepTracts.change_bound),
   ("root_mean", ``SweepTracts.root_mean),
   ("branch_mean", ``SweepTracts.branch_mean),
   ("neutral_match", ``SweepTracts.neutral_match),
   ("root_covariance", ``SweepTracts.root_covariance),
   ("branch_covariance", ``SweepTracts.branch_covariance),
   ("neutral_tree_covariance", ``SweepTracts.neutral_tree_covariance),
   ("integrated_envelope", ``SweepTracts.integrated_envelope),
   ("neutral_width", ``SweepTracts.neutral_width),
   ("neutral_chromosome", ``SweepTracts.neutral_chromosome),
   ("founder", ``SweepTracts.founder),
   ("core_certificate", ``SweepTracts.core_certificate),
   ("tree_marker", ``SweepTracts.tree_marker),
   ("neutral_survival", ``SweepTracts.neutral_survival),
   ("preserved_pair", ``SweepTracts.preserved_pair),
   ("hard_sweep_profile", ``SweepTracts.hard_sweep_profile),
   ("sweep_profile", ``SweepTracts.sweep_profile),
   ("sweep_gain", ``SweepTracts.sweep_gain),
   ("sweep_centre", ``SweepTracts.sweep_centre),
   ("sweep_first", ``SweepTracts.sweep_first),
   ("switch_probability", ``SweepTracts.switch_probability),
   ("visits_bound", ``SweepTracts.visits_bound),
   ("simultaneous_capture", ``SweepTracts.simultaneous_capture),
   ("grid_survival", ``SweepTracts.grid_survival),
   ("visited_mean", ``SweepTracts.visited_mean),
   ("reset_derivative", ``SweepTracts.reset_derivative),
   ("grid_upper", ``SweepTracts.grid_upper),
   ("sweep_reach", ``SweepTracts.sweep_reach),
   ("sweep_chromosome", ``SweepTracts.sweep_chromosome),
   ("depth_bound", ``SweepTracts.depth_bound),
   ("root_depth", ``SweepTracts.root_depth),
   ("finite_comparison", ``SweepTracts.finite_comparison),
   ("hard_sweep_comparison", ``SweepTracts.hard_sweep_comparison),
   ("small_window", ``SweepTracts.small_window),
   ("vanishing_ratios", ``SweepTracts.vanishing_ratios),
   ("covariance_decay", ``SweepTracts.covariance_decay),
   ("root_threshold", ``SweepTracts.root_threshold),
   ("root_reach", ``SweepTracts.root_reach),
   ("offspring_mean", ``SweepTracts.offspring_mean),
   ("offspring_inverse", ``SweepTracts.offspring_inverse),
   ("fitness_moment", ``SweepTracts.fitness_moment),
   ("zero_bound", ``SweepTracts.zero_bound),
   ("odds_growth", ``SweepTracts.odds_growth),
   ("drift_comparison", ``SweepTracts.drift_comparison),
   ("extinction", ``SweepTracts.extinction),
   ("merit_increase", ``SweepTracts.merit_increase),
   ("absorption_bound", ``SweepTracts.absorption_bound),
   ("fixation", ``SweepTracts.fixation),
   ("logarithmic_window", ``SweepTracts.logarithmic_window),
   ("choose_cutoff", ``SweepTracts.choose_cutoff),
   ("block_loss", ``SweepTracts.block_loss),
   ("total_loss", ``SweepTracts.total_loss),
   ("selected_flow", ``SweepTracts.selected_flow),
   ("sweep_upper", ``SweepTracts.sweep_upper),
   ("class_growth", ``SweepTracts.class_growth),
   ("path_fixation", ``SweepTracts.path_fixation),
   ("descendant_bound", ``SweepTracts.descendant_bound),
   ("irregular_probability", ``SweepTracts.irregular_probability),
   ("gain_upper", ``SweepTracts.gain_upper),
   ("block_parameters", ``SweepTracts.block_parameters),
   ("distance_bound", ``SweepTracts.distance_bound),
   ("logarithmic_upper", ``SweepTracts.logarithmic_upper),
   ("conditional_failure", ``SweepTracts.conditional_failure),
   ("small_lap", ``SweepTracts.small_lap),
   ("small_evolution", ``SweepTracts.small_evolution),
   ("small_excess", ``SweepTracts.small_excess),
   ("threshold_reversal", ``SweepTracts.threshold_reversal),
   ("binary_step", ``SweepTracts.binary_step),
   ("projected_good", ``SweepTracts.projected_good),
   ("pair_flip", ``SweepTracts.pair_flip),
   ("count_flips", ``SweepTracts.count_flips),
   ("root_flips", ``SweepTracts.root_flips),
   ("small_solution", ``SweepTracts.small_solution),
   ("width_reversal", ``SweepTracts.width_reversal),
   ("concordance_profile", ``SweepTracts.concordance_profile),
   ("overlay_covariance", ``SweepTracts.overlay_covariance),
   ("integrated_concordance_gain", ``SweepTracts.integrated_concordance_gain),
   ("overlay_reach", ``SweepTracts.overlay_reach),
   ("independent_reach", ``SweepTracts.independent_reach),
   ("independent_transform", ``SweepTracts.independent_transform),
   ("one_sided_mean_addition", ``SweepTracts.one_sided_mean_addition),
   ("exponential_mean", ``SweepTracts.exponential_mean),
   ("exponential_core_transform", ``SweepTracts.exponential_core_transform),
   ("markov_capture_transform", ``SweepTracts.markov_capture_transform),
   ("conditional_transform", ``SweepTracts.conditional_transform),
   ("markov_mean", ``SweepTracts.markov_mean),
   ("concordant_conditional_gain", ``SweepTracts.concordant_conditional_gain)]

meta def solutionResults : List Name :=
  [``SweepTractsChallenge.jump_reversible,
   ``SweepTractsChallenge.reset_mass,
   ``SweepTractsChallenge.reset_reversible,
   ``SweepTractsChallenge.joint_splice,
   ``SweepTractsChallenge.reset_expansion,
   ``SweepTractsChallenge.level_eigenvalue,
   ``SweepTractsChallenge.profile_polynomial,
   ``SweepTractsChallenge.first_threshold,
   ``SweepTractsChallenge.conditional_profile,
   ``SweepTractsChallenge.covariance_series,
   ``SweepTractsChallenge.neutral_threshold,
   ``SweepTractsChallenge.first_refresh,
   ``SweepTractsChallenge.killed_unique,
   ``SweepTractsChallenge.escape_from_mean,
   ``SweepTractsChallenge.refresh_integral,
   ``SweepTractsChallenge.two_sides,
   ``SweepTractsChallenge.energy_formula,
   ``SweepTractsChallenge.neutral_energy_bound,
   ``SweepTractsChallenge.poisson,
   ``SweepTractsChallenge.integrated_covariance,
   ``SweepTractsChallenge.pair_mean,
   ``SweepTractsChallenge.triple_mean,
   ``SweepTractsChallenge.linked_pairs,
   ``SweepTractsChallenge.edge_overlap,
   ``SweepTractsChallenge.increment_bound,
   ``SweepTractsChallenge.overlap_bound,
   ``SweepTractsChallenge.triplet_split,
   ``SweepTractsChallenge.change_product,
   ``SweepTractsChallenge.change_bound,
   ``SweepTractsChallenge.root_mean,
   ``SweepTractsChallenge.branch_mean,
   ``SweepTractsChallenge.neutral_match,
   ``SweepTractsChallenge.root_covariance,
   ``SweepTractsChallenge.branch_covariance,
   ``SweepTractsChallenge.neutral_tree_covariance,
   ``SweepTractsChallenge.integrated_envelope,
   ``SweepTractsChallenge.neutral_width,
   ``SweepTractsChallenge.neutral_chromosome,
   ``SweepTractsChallenge.founder,
   ``SweepTractsChallenge.core_certificate,
   ``SweepTractsChallenge.tree_marker,
   ``SweepTractsChallenge.neutral_survival,
   ``SweepTractsChallenge.preserved_pair,
   ``SweepTractsChallenge.hard_sweep_profile,
   ``SweepTractsChallenge.sweep_profile,
   ``SweepTractsChallenge.sweep_gain,
   ``SweepTractsChallenge.sweep_centre,
   ``SweepTractsChallenge.sweep_first,
   ``SweepTractsChallenge.switch_probability,
   ``SweepTractsChallenge.visits_bound,
   ``SweepTractsChallenge.simultaneous_capture,
   ``SweepTractsChallenge.grid_survival,
   ``SweepTractsChallenge.visited_mean,
   ``SweepTractsChallenge.reset_derivative,
   ``SweepTractsChallenge.grid_upper,
   ``SweepTractsChallenge.sweep_reach,
   ``SweepTractsChallenge.sweep_chromosome,
   ``SweepTractsChallenge.depth_bound,
   ``SweepTractsChallenge.root_depth,
   ``SweepTractsChallenge.finite_comparison,
   ``SweepTractsChallenge.hard_sweep_comparison,
   ``SweepTractsChallenge.small_window,
   ``SweepTractsChallenge.vanishing_ratios,
   ``SweepTractsChallenge.covariance_decay,
   ``SweepTractsChallenge.root_threshold,
   ``SweepTractsChallenge.root_reach,
   ``SweepTractsChallenge.offspring_mean,
   ``SweepTractsChallenge.offspring_inverse,
   ``SweepTractsChallenge.fitness_moment,
   ``SweepTractsChallenge.zero_bound,
   ``SweepTractsChallenge.odds_growth,
   ``SweepTractsChallenge.drift_comparison,
   ``SweepTractsChallenge.extinction,
   ``SweepTractsChallenge.merit_increase,
   ``SweepTractsChallenge.absorption_bound,
   ``SweepTractsChallenge.fixation,
   ``SweepTractsChallenge.logarithmic_window,
   ``SweepTractsChallenge.choose_cutoff,
   ``SweepTractsChallenge.block_loss,
   ``SweepTractsChallenge.total_loss,
   ``SweepTractsChallenge.selected_flow,
   ``SweepTractsChallenge.sweep_upper,
   ``SweepTractsChallenge.class_growth,
   ``SweepTractsChallenge.path_fixation,
   ``SweepTractsChallenge.descendant_bound,
   ``SweepTractsChallenge.irregular_probability,
   ``SweepTractsChallenge.gain_upper,
   ``SweepTractsChallenge.block_parameters,
   ``SweepTractsChallenge.distance_bound,
   ``SweepTractsChallenge.logarithmic_upper,
   ``SweepTractsChallenge.conditional_failure,
   ``SweepTractsChallenge.small_lap,
   ``SweepTractsChallenge.small_evolution,
   ``SweepTractsChallenge.small_excess,
   ``SweepTractsChallenge.threshold_reversal,
   ``SweepTractsChallenge.binary_step,
   ``SweepTractsChallenge.projected_good,
   ``SweepTractsChallenge.pair_flip,
   ``SweepTractsChallenge.count_flips,
   ``SweepTractsChallenge.root_flips,
   ``SweepTractsChallenge.small_solution,
   ``SweepTractsChallenge.width_reversal,
   ``SweepTractsChallenge.concordance_profile,
   ``SweepTractsChallenge.overlay_covariance,
   ``SweepTractsChallenge.integrated_concordance_gain,
   ``SweepTractsChallenge.overlay_reach,
   ``SweepTractsChallenge.independent_reach,
   ``SweepTractsChallenge.independent_transform,
   ``SweepTractsChallenge.one_sided_mean_addition,
   ``SweepTractsChallenge.exponential_mean,
   ``SweepTractsChallenge.exponential_core_transform,
   ``SweepTractsChallenge.markov_capture_transform,
   ``SweepTractsChallenge.conditional_transform,
   ``SweepTractsChallenge.markov_mean,
   ``SweepTractsChallenge.concordant_conditional_gain]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`SweepTracts).isPrefixOf m && m != `SweepTracts.Challenge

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
