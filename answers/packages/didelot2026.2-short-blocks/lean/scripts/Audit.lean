module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all ThreeStateBlocks.Blocks
import all ThreeStateBlocks.Calibration
import all ThreeStateBlocks.Defs
import all ThreeStateBlocks.Endpoint
import all ThreeStateBlocks.Fork
import all ThreeStateBlocks.ForkRank
import all ThreeStateBlocks.Frame
import all ThreeStateBlocks.Interpolation
import all ThreeStateBlocks.Invert
import all ThreeStateBlocks.Known
import all ThreeStateBlocks.Main
import all ThreeStateBlocks.Mimic
import all ThreeStateBlocks.Model
import all ThreeStateBlocks.ModelDefs
import all ThreeStateBlocks.Modes
import all ThreeStateBlocks.Moments
import all ThreeStateBlocks.Observe
import all ThreeStateBlocks.Order
import all ThreeStateBlocks.Origin
import all ThreeStateBlocks.OriginDefs
import all ThreeStateBlocks.Rational
import all ThreeStateBlocks.Reduced
import all ThreeStateBlocks.ReducedDefs
import all ThreeStateBlocks.Sharp
import all ThreeStateBlocks.Singular
import all ThreeStateBlocks.Source
import all ThreeStateBlocks.SourceDefs
import all ThreeStateBlocks.Stats
import all ThreeStateBlocks.Solution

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
  [("forkRows", ``ThreeStateBlocks.forkRows),
   ("forkDet", ``ThreeStateBlocks.forkDet),
   ("stationaryFork", ``ThreeStateBlocks.stationaryFork),
   ("stationary_and_lumping", ``ThreeStateBlocks.stationary_and_lumping),
   ("projectWord", ``ThreeStateBlocks.projectWord),
   ("equalEmissions", ``ThreeStateBlocks.equalEmissions),
   ("collapse_equal_emissions", ``ThreeStateBlocks.collapse_equal_emissions),
   ("increasing", ``ThreeStateBlocks.increasing),
   ("sourceValidity", ``ThreeStateBlocks.sourceValidity),
   ("decodeSource", ``ThreeStateBlocks.decodeSource),
   ("realize", ``ThreeStateBlocks.realize),
   ("runKernel", ``ThreeStateBlocks.runKernel),
   ("letterProbability", ``ThreeStateBlocks.letterProbability),
   ("nestedSource", ``ThreeStateBlocks.nestedSource),
   ("priorRatio", ``ThreeStateBlocks.priorRatio),
   ("tagStationary", ``ThreeStateBlocks.tagStationary),
   ("mergeTags", ``ThreeStateBlocks.mergeTags),
   ("tagLikelihood", ``ThreeStateBlocks.tagLikelihood),
   ("calibratedRate", ``ThreeStateBlocks.calibratedRate),
   ("anyFraction", ``ThreeStateBlocks.anyFraction),
   ("calibrationBands", ``ThreeStateBlocks.calibrationBands),
   ("originBounds", ``ThreeStateBlocks.originBounds),
   ("posteriorContrast", ``ThreeStateBlocks.posteriorContrast),
   ("independentMoments", ``ThreeStateBlocks.independentMoments),
   ("independentDistinct", ``ThreeStateBlocks.independentDistinct),
   ("conditional_block_full_rank", ``ThreeStateBlocks.conditional_block_full_rank),
   ("independentPairs", ``ThreeStateBlocks.independentPairs),
   ("futurePairs", ``ThreeStateBlocks.futurePairs),
   ("splitBlock", ``ThreeStateBlocks.splitBlock),
   ("rankBound", ``ThreeStateBlocks.rankBound),
   ("reverseKernel", ``ThreeStateBlocks.reverseKernel),
   ("stationaryBlock", ``ThreeStateBlocks.stationaryBlock),
   ("rankCriterion", ``ThreeStateBlocks.rankCriterion),
   ("rankDistinct", ``ThreeStateBlocks.rankDistinct),
   ("four_symbols_detect_order", ``ThreeStateBlocks.four_symbols_detect_order),
   ("rankFork", ``ThreeStateBlocks.rankFork),
   ("observable", ``ThreeStateBlocks.observable),
   ("fromProbes", ``ThreeStateBlocks.fromProbes),
   ("transitionFrame", ``ThreeStateBlocks.transitionFrame),
   ("productFrame", ``ThreeStateBlocks.productFrame),
   ("covarianceModes", ``ThreeStateBlocks.covarianceModes),
   ("two_covariance_modes", ``ThreeStateBlocks.two_covariance_modes),
   ("pairedMoment", ``ThreeStateBlocks.pairedMoment),
   ("tripleMoment", ``ThreeStateBlocks.tripleMoment),
   ("fourthMoment", ``ThreeStateBlocks.fourthMoment),
   ("statsFour", ``ThreeStateBlocks.statsFour),
   ("statsFive", ``ThreeStateBlocks.statsFive),
   ("singularProjection", ``ThreeStateBlocks.singularProjection),
   ("singularBinary", ``ThreeStateBlocks.singularBinary),
   ("orderExact", ``ThreeStateBlocks.orderExact),
   ("singularAlias", ``ThreeStateBlocks.singularAlias),
   ("reproduceTriple", ``ThreeStateBlocks.reproduceTriple),
   ("tripleRange", ``ThreeStateBlocks.tripleRange),
   ("tripleMimic", ``ThreeStateBlocks.tripleMimic),
   ("positiveMimic", ``ThreeStateBlocks.positiveMimic),
   ("three_symbols_sharp", ``ThreeStateBlocks.three_symbols_sharp),
   ("orderedSharp", ``ThreeStateBlocks.orderedSharp),
   ("zeroContrast", ``ThreeStateBlocks.zeroContrast),
   ("identifyModes", ``ThreeStateBlocks.identifyModes),
   ("identifyBalanced", ``ThreeStateBlocks.identifyBalanced),
   ("identifyParams", ``ThreeStateBlocks.identifyParams),
   ("balancedFour", ``ThreeStateBlocks.balancedFour),
   ("fiveIdentify", ``ThreeStateBlocks.fiveIdentify),
   ("five_symbols_identify", ``ThreeStateBlocks.five_symbols_identify),
   ("fiveOrdered", ``ThreeStateBlocks.fiveOrdered),
   ("fiveSharp", ``ThreeStateBlocks.fiveSharp),
   ("centerIdentity", ``ThreeStateBlocks.centerIdentity),
   ("knownCenter", ``ThreeStateBlocks.knownCenter),
   ("knownSharp", ``ThreeStateBlocks.knownSharp),
   ("branchFive", ``ThreeStateBlocks.branchFive),
   ("branchFour", ``ThreeStateBlocks.branchFour),
   ("calibratedFive", ``ThreeStateBlocks.calibratedFive),
   ("sourceOrigins", ``ThreeStateBlocks.sourceOrigins)]

meta def solutionResults : List Name :=
  [``ThreeStateBlocksDraft.forkRows,
   ``ThreeStateBlocksDraft.forkDet,
   ``ThreeStateBlocksDraft.stationaryFork,
   ``ThreeStateBlocksDraft.stationary_and_lumping,
   ``ThreeStateBlocksDraft.projectWord,
   ``ThreeStateBlocksDraft.equalEmissions,
   ``ThreeStateBlocksDraft.collapse_equal_emissions,
   ``ThreeStateBlocksDraft.increasing,
   ``ThreeStateBlocksDraft.sourceValidity,
   ``ThreeStateBlocksDraft.decodeSource,
   ``ThreeStateBlocksDraft.realize,
   ``ThreeStateBlocksDraft.runKernel,
   ``ThreeStateBlocksDraft.letterProbability,
   ``ThreeStateBlocksDraft.nestedSource,
   ``ThreeStateBlocksDraft.priorRatio,
   ``ThreeStateBlocksDraft.tagStationary,
   ``ThreeStateBlocksDraft.mergeTags,
   ``ThreeStateBlocksDraft.tagLikelihood,
   ``ThreeStateBlocksDraft.calibratedRate,
   ``ThreeStateBlocksDraft.anyFraction,
   ``ThreeStateBlocksDraft.calibrationBands,
   ``ThreeStateBlocksDraft.originBounds,
   ``ThreeStateBlocksDraft.posteriorContrast,
   ``ThreeStateBlocksDraft.independentMoments,
   ``ThreeStateBlocksDraft.independentDistinct,
   ``ThreeStateBlocksDraft.conditional_block_full_rank,
   ``ThreeStateBlocksDraft.independentPairs,
   ``ThreeStateBlocksDraft.futurePairs,
   ``ThreeStateBlocksDraft.splitBlock,
   ``ThreeStateBlocksDraft.rankBound,
   ``ThreeStateBlocksDraft.reverseKernel,
   ``ThreeStateBlocksDraft.stationaryBlock,
   ``ThreeStateBlocksDraft.rankCriterion,
   ``ThreeStateBlocksDraft.rankDistinct,
   ``ThreeStateBlocksDraft.four_symbols_detect_order,
   ``ThreeStateBlocksDraft.rankFork,
   ``ThreeStateBlocksDraft.observable,
   ``ThreeStateBlocksDraft.fromProbes,
   ``ThreeStateBlocksDraft.transitionFrame,
   ``ThreeStateBlocksDraft.productFrame,
   ``ThreeStateBlocksDraft.covarianceModes,
   ``ThreeStateBlocksDraft.two_covariance_modes,
   ``ThreeStateBlocksDraft.pairedMoment,
   ``ThreeStateBlocksDraft.tripleMoment,
   ``ThreeStateBlocksDraft.fourthMoment,
   ``ThreeStateBlocksDraft.statsFour,
   ``ThreeStateBlocksDraft.statsFive,
   ``ThreeStateBlocksDraft.singularProjection,
   ``ThreeStateBlocksDraft.singularBinary,
   ``ThreeStateBlocksDraft.orderExact,
   ``ThreeStateBlocksDraft.singularAlias,
   ``ThreeStateBlocksDraft.reproduceTriple,
   ``ThreeStateBlocksDraft.tripleRange,
   ``ThreeStateBlocksDraft.tripleMimic,
   ``ThreeStateBlocksDraft.positiveMimic,
   ``ThreeStateBlocksDraft.three_symbols_sharp,
   ``ThreeStateBlocksDraft.orderedSharp,
   ``ThreeStateBlocksDraft.zeroContrast,
   ``ThreeStateBlocksDraft.identifyModes,
   ``ThreeStateBlocksDraft.identifyBalanced,
   ``ThreeStateBlocksDraft.identifyParams,
   ``ThreeStateBlocksDraft.balancedFour,
   ``ThreeStateBlocksDraft.fiveIdentify,
   ``ThreeStateBlocksDraft.five_symbols_identify,
   ``ThreeStateBlocksDraft.fiveOrdered,
   ``ThreeStateBlocksDraft.fiveSharp,
   ``ThreeStateBlocksDraft.centerIdentity,
   ``ThreeStateBlocksDraft.knownCenter,
   ``ThreeStateBlocksDraft.knownSharp,
   ``ThreeStateBlocksDraft.branchFive,
   ``ThreeStateBlocksDraft.branchFour,
   ``ThreeStateBlocksDraft.calibratedFive,
   ``ThreeStateBlocksDraft.sourceOrigins]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`ThreeStateBlocks).isPrefixOf m && m != `ThreeStateBlocks.Challenge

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
