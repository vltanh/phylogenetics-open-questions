module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all RateMoment.Adjustment
import all RateMoment.AllStatistics
import all RateMoment.Bounds
import all RateMoment.Defs
import all RateMoment.Discontinuity
import all RateMoment.EdgeClasses
import all RateMoment.Embed
import all RateMoment.Features
import all RateMoment.Grid
import all RateMoment.GridDefs
import all RateMoment.InverseLevel
import all RateMoment.LawDefs
import all RateMoment.Laws
import all RateMoment.Level
import all RateMoment.Local
import all RateMoment.Main
import all RateMoment.Masks
import all RateMoment.Mixtures
import all RateMoment.Padding
import all RateMoment.PointMass
import all RateMoment.ProbePair
import all RateMoment.Residual
import all RateMoment.Separation
import all RateMoment.Sharp
import all RateMoment.Smoothing
import all RateMoment.StatisticDefs
import all RateMoment.Statistics
import all RateMoment.TransformPair
import all RateMoment.Tripod
import all RateMoment.TripodDefs
import all RateMoment.Witnesses
import all RateMoment.Solution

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
  [("tripod_iff", ``RateMoment.tripod_iff),
   ("law_tripod_iff", ``RateMoment.law_tripod_iff),
   ("clock_comparison", ``RateMoment.clock_comparison),
   ("law_clock_comparison", ``RateMoment.law_clock_comparison),
   ("signed_moment", ``RateMoment.signed_moment),
   ("response_off", ``RateMoment.response_off),
   ("response_nonzero", ``RateMoment.response_nonzero),
   ("transform_neighborhood", ``RateMoment.transform_neighborhood),
   ("tripod_neighborhood", ``RateMoment.tripod_neighborhood),
   ("identified_iff", ``RateMoment.identified_iff),
   ("identified_capped_iff", ``RateMoment.identified_capped_iff),
   ("identified_laws_iff", ``RateMoment.identified_laws_iff),
   ("laplace_feature_iff", ``RateMoment.laplace_feature_iff),
   ("correlation_lower", ``RateMoment.correlation_lower),
   ("slope_lower", ``RateMoment.slope_lower),
   ("correlation_upper", ``RateMoment.correlation_upper),
   ("correlation_upper_strict", ``RateMoment.correlation_upper_strict),
   ("strict_lower", ``RateMoment.strict_lower),
   ("clock_identified_iff", ``RateMoment.clock_identified_iff),
   ("law_clock_iff", ``RateMoment.law_clock_iff),
   ("cap_one_dirac", ``RateMoment.cap_one_dirac),
   ("point_mass_iff", ``RateMoment.point_mass_iff),
   ("point_mass_recovery", ``RateMoment.point_mass_recovery),
   ("edge_identified_iff", ``RateMoment.edge_identified_iff),
   ("separating_pair", ``RateMoment.separating_pair),
   ("bridge_pair", ``RateMoment.bridge_pair),
   ("smoothed_identification", ``RateMoment.smoothed_identification),
   ("statistic_identified_iff", ``RateMoment.statistic_identified_iff),
   ("constant_rate_identified", ``RateMoment.constant_rate_identified),
   ("constant_rate_witness", ``RateMoment.constant_rate_witness),
   ("constant_rate_discontinuous", ``RateMoment.constant_rate_discontinuous),
   ("strict_transform_pair", ``RateMoment.strict_transform_pair),
   ("realize_transform_pair", ``RateMoment.realize_transform_pair),
   ("arbitrary_statistic_iff", ``RateMoment.arbitrary_statistic_iff),
   ("attainable_iff", ``RateMoment.attainable_iff),
   ("positive_attainable_iff", ``RateMoment.positive_attainable_iff),
   ("moment_one_iff", ``RateMoment.moment_one_iff),
   ("attainable_mono", ``RateMoment.attainable_mono),
   ("exact_second_iff", ``RateMoment.exact_second_iff),
   ("two_rates", ``RateMoment.two_rates),
   ("inverse_level_interval", ``RateMoment.inverse_level_interval),
   ("length_region_iff", ``RateMoment.length_region_iff),
   ("positive_length_iff", ``RateMoment.positive_length_iff),
   ("noisy_attainable_iff", ``RateMoment.noisy_attainable_iff),
   ("inverse_error_bound", ``RateMoment.inverse_error_bound),
   ("optimal_local_condition", ``RateMoment.optimal_local_condition),
   ("inverse_error_with_law_mismatch", ``RateMoment.inverse_error_with_law_mismatch),
   ("binary_contrast_valid", ``RateMoment.binary_contrast_valid),
   ("arbitrarily_close_readouts", ``RateMoment.arbitrarily_close_readouts),
   ("positive_close_readouts", ``RateMoment.positive_close_readouts)]

meta def solutionResults : List Name :=
  [``RateMomentChallenge.tripod_iff,
   ``RateMomentChallenge.law_tripod_iff,
   ``RateMomentChallenge.clock_comparison,
   ``RateMomentChallenge.law_clock_comparison,
   ``RateMomentChallenge.signed_moment,
   ``RateMomentChallenge.response_off,
   ``RateMomentChallenge.response_nonzero,
   ``RateMomentChallenge.transform_neighborhood,
   ``RateMomentChallenge.tripod_neighborhood,
   ``RateMomentChallenge.identified_iff,
   ``RateMomentChallenge.identified_capped_iff,
   ``RateMomentChallenge.identified_laws_iff,
   ``RateMomentChallenge.laplace_feature_iff,
   ``RateMomentChallenge.correlation_lower,
   ``RateMomentChallenge.slope_lower,
   ``RateMomentChallenge.correlation_upper,
   ``RateMomentChallenge.correlation_upper_strict,
   ``RateMomentChallenge.strict_lower,
   ``RateMomentChallenge.clock_identified_iff,
   ``RateMomentChallenge.law_clock_iff,
   ``RateMomentChallenge.cap_one_dirac,
   ``RateMomentChallenge.point_mass_iff,
   ``RateMomentChallenge.point_mass_recovery,
   ``RateMomentChallenge.edge_identified_iff,
   ``RateMomentChallenge.separating_pair,
   ``RateMomentChallenge.bridge_pair,
   ``RateMomentChallenge.smoothed_identification,
   ``RateMomentChallenge.statistic_identified_iff,
   ``RateMomentChallenge.constant_rate_identified,
   ``RateMomentChallenge.constant_rate_witness,
   ``RateMomentChallenge.constant_rate_discontinuous,
   ``RateMomentChallenge.strict_transform_pair,
   ``RateMomentChallenge.realize_transform_pair,
   ``RateMomentChallenge.arbitrary_statistic_iff,
   ``RateMomentChallenge.attainable_iff,
   ``RateMomentChallenge.positive_attainable_iff,
   ``RateMomentChallenge.moment_one_iff,
   ``RateMomentChallenge.attainable_mono,
   ``RateMomentChallenge.exact_second_iff,
   ``RateMomentChallenge.two_rates,
   ``RateMomentChallenge.inverse_level_interval,
   ``RateMomentChallenge.length_region_iff,
   ``RateMomentChallenge.positive_length_iff,
   ``RateMomentChallenge.noisy_attainable_iff,
   ``RateMomentChallenge.inverse_error_bound,
   ``RateMomentChallenge.optimal_local_condition,
   ``RateMomentChallenge.inverse_error_with_law_mismatch,
   ``RateMomentChallenge.binary_contrast_valid,
   ``RateMomentChallenge.arbitrarily_close_readouts,
   ``RateMomentChallenge.positive_close_readouts]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`RateMoment).isPrefixOf m && m != `RateMoment.Challenge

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
