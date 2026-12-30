module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all RTDMosaic.Alignment
import all RTDMosaic.Arbitrary
import all RTDMosaic.Blocks
import all RTDMosaic.Budget
import all RTDMosaic.BudgetDefs
import all RTDMosaic.Calibration
import all RTDMosaic.Centre
import all RTDMosaic.Confidence
import all RTDMosaic.Decoded
import all RTDMosaic.Defs
import all RTDMosaic.Detector
import all RTDMosaic.Fibre
import all RTDMosaic.Fragments
import all RTDMosaic.Geometry
import all RTDMosaic.Greedy
import all RTDMosaic.Histograms
import all RTDMosaic.Main
import all RTDMosaic.Margin
import all RTDMosaic.Occurrences
import all RTDMosaic.Path
import all RTDMosaic.Robust
import all RTDMosaic.Scale
import all RTDMosaic.ScanDefs
import all RTDMosaic.Separator
import all RTDMosaic.Sharp
import all RTDMosaic.TestDefs
import all RTDMosaic.TileDefs
import all RTDMosaic.Tiles
import all RTDMosaic.Uniform
import all RTDMosaic.Visibility
import all RTDMosaic.Windows
import all RTDMosaic.Witness
import all RTDMosaic.Solution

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
  [("window_train_cons", ``RTDMosaic.window_train_cons),
   ("histogram_a", ``RTDMosaic.histogram_a),
   ("histogram_c", ``RTDMosaic.histogram_c),
   ("histogram_ca", ``RTDMosaic.histogram_ca),
   ("histogram_ac", ``RTDMosaic.histogram_ac),
   ("histogram_other", ``RTDMosaic.histogram_other),
   ("same_data_short_equal", ``RTDMosaic.same_data_short_equal),
   ("short_profile_fibre", ``RTDMosaic.short_profile_fibre),
   ("interior_permutation_data", ``RTDMosaic.interior_permutation_data),
   ("observe_iff", ``RTDMosaic.observe_iff),
   ("separator_data", ``RTDMosaic.separator_data),
   ("full_fibre", ``RTDMosaic.full_fibre),
   ("arbitrary_bound_mosaic_profiles", ``RTDMosaic.arbitrary_bound_mosaic_profiles),
   ("family_lengths", ``RTDMosaic.family_lengths),
   ("family_single_crossover", ``RTDMosaic.family_single_crossover),
   ("family_novel", ``RTDMosaic.family_novel),
   ("family_profiles", ``RTDMosaic.family_profiles),
   ("no_raw_parent_classifier", ``RTDMosaic.no_raw_parent_classifier),
   ("family_randomized_error_sum", ``RTDMosaic.family_randomized_error_sum),
   ("family_worst_error", ``RTDMosaic.family_worst_error),
   ("equal_histograms_equal_moments", ``RTDMosaic.equal_histograms_equal_moments),
   ("greedy_filter_lower", ``RTDMosaic.greedy_filter_lower),
   ("suffix_recurrence", ``RTDMosaic.suffix_recurrence),
   ("suffix_terminal", ``RTDMosaic.suffix_terminal),
   ("suffix_boundary_summary", ``RTDMosaic.suffix_boundary_summary),
   ("prefix_summary_extend", ``RTDMosaic.prefix_summary_extend),
   ("literal_starts_take", ``RTDMosaic.literal_starts_take),
   ("literal_starts_drop", ``RTDMosaic.literal_starts_drop),
   ("fragment_boundaries", ``RTDMosaic.fragment_boundaries),
   ("bellman_bound", ``RTDMosaic.bellman_bound),
   ("bellman_attains", ``RTDMosaic.bellman_attains),
   ("optimum", ``RTDMosaic.optimum),
   ("gain_nonnegative", ``RTDMosaic.gain_nonnegative),
   ("margin_sum", ``RTDMosaic.margin_sum),
   ("pure_bound", ``RTDMosaic.pure_bound),
   ("gain_lower", ``RTDMosaic.gain_lower),
   ("switches_lipschitz", ``RTDMosaic.switches_lipschitz),
   ("dense_stability", ``RTDMosaic.dense_stability),
   ("dense_exact", ``RTDMosaic.dense_exact),
   ("switch_count_bound", ``RTDMosaic.switch_count_bound),
   ("locate", ``RTDMosaic.locate),
   ("gain_spaced", ``RTDMosaic.gain_spaced),
   ("stable_fit", ``RTDMosaic.stable_fit),
   ("regret_bound", ``RTDMosaic.regret_bound),
   ("rank_small", ``RTDMosaic.rank_small),
   ("rank_exceeds", ``RTDMosaic.rank_exceeds),
   ("cutoff_exists", ``RTDMosaic.cutoff_exists),
   ("rank_control", ``RTDMosaic.rank_control),
   ("simultaneous_coverage", ``RTDMosaic.simultaneous_coverage),
   ("exact_detection", ``RTDMosaic.exact_detection),
   ("restricted_cost", ``RTDMosaic.restricted_cost),
   ("feasible_restrictions", ``RTDMosaic.feasible_restrictions),
   ("region_criterion", ``RTDMosaic.region_criterion),
   ("local_contrast", ``RTDMosaic.local_contrast),
   ("zero_other", ``RTDMosaic.zero_other),
   ("transformed_distance", ``RTDMosaic.transformed_distance),
   ("discrepancy_exact", ``RTDMosaic.discrepancy_exact),
   ("panel_gap", ``RTDMosaic.panel_gap),
   ("family_windows", ``RTDMosaic.family_windows),
   ("test_gain_exact", ``RTDMosaic.test_gain_exact),
   ("tile_expansion", ``RTDMosaic.tile_expansion),
   ("tile_length", ``RTDMosaic.tile_length),
   ("code_length", ``RTDMosaic.code_length),
   ("code_profiles", ``RTDMosaic.code_profiles),
   ("code_windows", ``RTDMosaic.code_windows),
   ("read_code", ``RTDMosaic.read_code),
   ("code_injective", ``RTDMosaic.code_injective),
   ("read_encode", ``RTDMosaic.read_encode),
   ("code_data", ``RTDMosaic.code_data),
   ("encode_recovery", ``RTDMosaic.encode_recovery),
   ("code_gain", ``RTDMosaic.code_gain),
   ("exact_test", ``RTDMosaic.exact_test),
   ("penalty_threshold", ``RTDMosaic.penalty_threshold),
   ("scale_windows", ``RTDMosaic.scale_windows),
   ("scale_contrast", ``RTDMosaic.scale_contrast),
   ("scale_margin", ``RTDMosaic.scale_margin),
   ("scale_detector", ``RTDMosaic.scale_detector),
   ("scale_rank", ``RTDMosaic.scale_rank),
   ("budget_dp", ``RTDMosaic.budget_dp),
   ("possible_match", ``RTDMosaic.possible_match),
   ("radius", ``RTDMosaic.radius),
   ("count_threshold", ``RTDMosaic.count_threshold),
   ("radius_lower", ``RTDMosaic.radius_lower)]

meta def solutionResults : List Name :=
  [``RTDMosaicChallenge.window_train_cons,
   ``RTDMosaicChallenge.histogram_a,
   ``RTDMosaicChallenge.histogram_c,
   ``RTDMosaicChallenge.histogram_ca,
   ``RTDMosaicChallenge.histogram_ac,
   ``RTDMosaicChallenge.histogram_other,
   ``RTDMosaicChallenge.same_data_short_equal,
   ``RTDMosaicChallenge.short_profile_fibre,
   ``RTDMosaicChallenge.interior_permutation_data,
   ``RTDMosaicChallenge.observe_iff,
   ``RTDMosaicChallenge.separator_data,
   ``RTDMosaicChallenge.full_fibre,
   ``RTDMosaicChallenge.arbitrary_bound_mosaic_profiles,
   ``RTDMosaicChallenge.family_lengths,
   ``RTDMosaicChallenge.family_single_crossover,
   ``RTDMosaicChallenge.family_novel,
   ``RTDMosaicChallenge.family_profiles,
   ``RTDMosaicChallenge.no_raw_parent_classifier,
   ``RTDMosaicChallenge.family_randomized_error_sum,
   ``RTDMosaicChallenge.family_worst_error,
   ``RTDMosaicChallenge.equal_histograms_equal_moments,
   ``RTDMosaicChallenge.greedy_filter_lower,
   ``RTDMosaicChallenge.suffix_recurrence,
   ``RTDMosaicChallenge.suffix_terminal,
   ``RTDMosaicChallenge.suffix_boundary_summary,
   ``RTDMosaicChallenge.prefix_summary_extend,
   ``RTDMosaicChallenge.literal_starts_take,
   ``RTDMosaicChallenge.literal_starts_drop,
   ``RTDMosaicChallenge.fragment_boundaries,
   ``RTDMosaicChallenge.bellman_bound,
   ``RTDMosaicChallenge.bellman_attains,
   ``RTDMosaicChallenge.optimum,
   ``RTDMosaicChallenge.gain_nonnegative,
   ``RTDMosaicChallenge.margin_sum,
   ``RTDMosaicChallenge.pure_bound,
   ``RTDMosaicChallenge.gain_lower,
   ``RTDMosaicChallenge.switches_lipschitz,
   ``RTDMosaicChallenge.dense_stability,
   ``RTDMosaicChallenge.dense_exact,
   ``RTDMosaicChallenge.switch_count_bound,
   ``RTDMosaicChallenge.locate,
   ``RTDMosaicChallenge.gain_spaced,
   ``RTDMosaicChallenge.stable_fit,
   ``RTDMosaicChallenge.regret_bound,
   ``RTDMosaicChallenge.rank_small,
   ``RTDMosaicChallenge.rank_exceeds,
   ``RTDMosaicChallenge.cutoff_exists,
   ``RTDMosaicChallenge.rank_control,
   ``RTDMosaicChallenge.simultaneous_coverage,
   ``RTDMosaicChallenge.exact_detection,
   ``RTDMosaicChallenge.restricted_cost,
   ``RTDMosaicChallenge.feasible_restrictions,
   ``RTDMosaicChallenge.region_criterion,
   ``RTDMosaicChallenge.local_contrast,
   ``RTDMosaicChallenge.zero_other,
   ``RTDMosaicChallenge.transformed_distance,
   ``RTDMosaicChallenge.discrepancy_exact,
   ``RTDMosaicChallenge.panel_gap,
   ``RTDMosaicChallenge.family_windows,
   ``RTDMosaicChallenge.test_gain_exact,
   ``RTDMosaicChallenge.tile_expansion,
   ``RTDMosaicChallenge.tile_length,
   ``RTDMosaicChallenge.code_length,
   ``RTDMosaicChallenge.code_profiles,
   ``RTDMosaicChallenge.code_windows,
   ``RTDMosaicChallenge.read_code,
   ``RTDMosaicChallenge.code_injective,
   ``RTDMosaicChallenge.read_encode,
   ``RTDMosaicChallenge.code_data,
   ``RTDMosaicChallenge.encode_recovery,
   ``RTDMosaicChallenge.code_gain,
   ``RTDMosaicChallenge.exact_test,
   ``RTDMosaicChallenge.penalty_threshold,
   ``RTDMosaicChallenge.scale_windows,
   ``RTDMosaicChallenge.scale_contrast,
   ``RTDMosaicChallenge.scale_margin,
   ``RTDMosaicChallenge.scale_detector,
   ``RTDMosaicChallenge.scale_rank,
   ``RTDMosaicChallenge.budget_dp,
   ``RTDMosaicChallenge.possible_match,
   ``RTDMosaicChallenge.radius,
   ``RTDMosaicChallenge.count_threshold,
   ``RTDMosaicChallenge.radius_lower]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`RTDMosaic).isPrefixOf m && m != `RTDMosaic.Challenge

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
