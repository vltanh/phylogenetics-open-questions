module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all CalibratedGap.Algebra
import all CalibratedGap.Channels
import all CalibratedGap.CoinDefs
import all CalibratedGap.Concentration
import all CalibratedGap.Defs
import all CalibratedGap.Grid
import all CalibratedGap.Hist
import all CalibratedGap.Kingman
import all CalibratedGap.Level
import all CalibratedGap.Main
import all CalibratedGap.Orbit
import all CalibratedGap.PolyDefs
import all CalibratedGap.Posterior
import all CalibratedGap.Power
import all CalibratedGap.PowerDefs
import all CalibratedGap.Product
import all CalibratedGap.ProductDefs
import all CalibratedGap.RankDefs
import all CalibratedGap.Ranks
import all CalibratedGap.ReportDefs
import all CalibratedGap.Reporting
import all CalibratedGap.Retention
import all CalibratedGap.Reuse
import all CalibratedGap.ScoreDefs
import all CalibratedGap.Sharp
import all CalibratedGap.Singleton
import all CalibratedGap.Triple
import all CalibratedGap.Solution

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
  [("reference_shift", ``CalibratedGap.reference_shift),
   ("nonnegativeGap", ``CalibratedGap.nonnegativeGap),
   ("histogram_convolution", ``CalibratedGap.histogram_convolution),
   ("tableSize", ``CalibratedGap.tableSize),
   ("tableWeight", ``CalibratedGap.tableWeight),
   ("jointLaw", ``CalibratedGap.jointLaw),
   ("compareProduct", ``CalibratedGap.compareProduct),
   ("bitProduct", ``CalibratedGap.bitProduct),
   ("indicatorCovariance", ``CalibratedGap.indicatorCovariance),
   ("bank_reuse_variance", ``CalibratedGap.bank_reuse_variance),
   ("pointMassLimit", ``CalibratedGap.pointMassLimit),
   ("composite_null_level", ``CalibratedGap.composite_null_level),
   ("allocatedLevel", ``CalibratedGap.allocatedLevel),
   ("exchangeableLevel", ``CalibratedGap.exchangeableLevel),
   ("reportTail", ``CalibratedGap.reportTail),
   ("calibratedReport", ``CalibratedGap.calibratedReport),
   ("sharpTail", ``CalibratedGap.sharpTail),
   ("posteriorMarginal", ``CalibratedGap.posteriorMarginal),
   ("robustReport", ``CalibratedGap.robustReport),
   ("kernelMixture", ``CalibratedGap.kernelMixture),
   ("kernelStationary", ``CalibratedGap.kernelStationary),
   ("prescribed_kingman_path", ``CalibratedGap.prescribed_kingman_path),
   ("historyLaw", ``CalibratedGap.historyLaw),
   ("historyBound", ``CalibratedGap.historyBound),
   ("rewardBound", ``CalibratedGap.rewardBound),
   ("reportBound", ``CalibratedGap.reportBound),
   ("finite_channel_tail_polynomial", ``CalibratedGap.finite_channel_tail_polynomial),
   ("polyDiff", ``CalibratedGap.polyDiff),
   ("grid_upper_bound", ``CalibratedGap.grid_upper_bound),
   ("gridSandwich", ``CalibratedGap.gridSandwich),
   ("gridAccuracy", ``CalibratedGap.gridAccuracy),
   ("priorShift", ``CalibratedGap.priorShift),
   ("discrepancyGrid", ``CalibratedGap.discrepancyGrid),
   ("mismatch_gap", ``CalibratedGap.mismatch_gap),
   ("triple_monotone", ``CalibratedGap.triple_monotone),
   ("triple_mean_monotone", ``CalibratedGap.triple_mean_monotone),
   ("meanEvidence", ``CalibratedGap.meanEvidence),
   ("tailEvidence", ``CalibratedGap.tailEvidence),
   ("uniformOrbit", ``CalibratedGap.uniformOrbit),
   ("tiltLaw", ``CalibratedGap.tiltLaw),
   ("oneTilt", ``CalibratedGap.oneTilt),
   ("tiltComparison", ``CalibratedGap.tiltComparison),
   ("orbit_tilt_tail", ``CalibratedGap.orbit_tilt_tail),
   ("exact_permutation_level", ``CalibratedGap.exact_permutation_level),
   ("monte_carlo_permutation_level", ``CalibratedGap.monte_carlo_permutation_level),
   ("singletonReference", ``CalibratedGap.singletonReference),
   ("maximalMass", ``CalibratedGap.maximalMass),
   ("antiReporter", ``CalibratedGap.antiReporter),
   ("falseSingleton", ``CalibratedGap.falseSingleton),
   ("antiSize", ``CalibratedGap.antiSize),
   ("retention", ``CalibratedGap.retention),
   ("tripleRetain", ``CalibratedGap.tripleRetain),
   ("starComparison", ``CalibratedGap.starComparison),
   ("mismatchComparison", ``CalibratedGap.mismatchComparison),
   ("finiteMgf", ``CalibratedGap.finiteMgf),
   ("finiteHoeffding", ``CalibratedGap.finiteHoeffding),
   ("starGap", ``CalibratedGap.starGap),
   ("singletonPower", ``CalibratedGap.singletonPower),
   ("speciesPower", ``CalibratedGap.speciesPower)]

meta def solutionResults : List Name :=
  [``CalibratedGapChallenge.reference_shift,
   ``CalibratedGapChallenge.nonnegativeGap,
   ``CalibratedGapChallenge.histogram_convolution,
   ``CalibratedGapChallenge.tableSize,
   ``CalibratedGapChallenge.tableWeight,
   ``CalibratedGapChallenge.jointLaw,
   ``CalibratedGapChallenge.compareProduct,
   ``CalibratedGapChallenge.bitProduct,
   ``CalibratedGapChallenge.indicatorCovariance,
   ``CalibratedGapChallenge.bank_reuse_variance,
   ``CalibratedGapChallenge.pointMassLimit,
   ``CalibratedGapChallenge.composite_null_level,
   ``CalibratedGapChallenge.allocatedLevel,
   ``CalibratedGapChallenge.exchangeableLevel,
   ``CalibratedGapChallenge.reportTail,
   ``CalibratedGapChallenge.calibratedReport,
   ``CalibratedGapChallenge.sharpTail,
   ``CalibratedGapChallenge.posteriorMarginal,
   ``CalibratedGapChallenge.robustReport,
   ``CalibratedGapChallenge.kernelMixture,
   ``CalibratedGapChallenge.kernelStationary,
   ``CalibratedGapChallenge.prescribed_kingman_path,
   ``CalibratedGapChallenge.historyLaw,
   ``CalibratedGapChallenge.historyBound,
   ``CalibratedGapChallenge.rewardBound,
   ``CalibratedGapChallenge.reportBound,
   ``CalibratedGapChallenge.finite_channel_tail_polynomial,
   ``CalibratedGapChallenge.polyDiff,
   ``CalibratedGapChallenge.grid_upper_bound,
   ``CalibratedGapChallenge.gridSandwich,
   ``CalibratedGapChallenge.gridAccuracy,
   ``CalibratedGapChallenge.priorShift,
   ``CalibratedGapChallenge.discrepancyGrid,
   ``CalibratedGapChallenge.mismatch_gap,
   ``CalibratedGapChallenge.triple_monotone,
   ``CalibratedGapChallenge.triple_mean_monotone,
   ``CalibratedGapChallenge.meanEvidence,
   ``CalibratedGapChallenge.tailEvidence,
   ``CalibratedGapChallenge.uniformOrbit,
   ``CalibratedGapChallenge.tiltLaw,
   ``CalibratedGapChallenge.oneTilt,
   ``CalibratedGapChallenge.tiltComparison,
   ``CalibratedGapChallenge.orbit_tilt_tail,
   ``CalibratedGapChallenge.exact_permutation_level,
   ``CalibratedGapChallenge.monte_carlo_permutation_level,
   ``CalibratedGapChallenge.singletonReference,
   ``CalibratedGapChallenge.maximalMass,
   ``CalibratedGapChallenge.antiReporter,
   ``CalibratedGapChallenge.falseSingleton,
   ``CalibratedGapChallenge.antiSize,
   ``CalibratedGapChallenge.retention,
   ``CalibratedGapChallenge.tripleRetain,
   ``CalibratedGapChallenge.starComparison,
   ``CalibratedGapChallenge.mismatchComparison,
   ``CalibratedGapChallenge.finiteMgf,
   ``CalibratedGapChallenge.finiteHoeffding,
   ``CalibratedGapChallenge.starGap,
   ``CalibratedGapChallenge.singletonPower,
   ``CalibratedGapChallenge.speciesPower]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`CalibratedGap).isPrefixOf m && m != `CalibratedGap.Challenge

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
