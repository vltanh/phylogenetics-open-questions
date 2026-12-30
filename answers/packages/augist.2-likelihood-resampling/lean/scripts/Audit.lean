module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all AugistLikelihood.Convolution
import all AugistLikelihood.CountDefs
import all AugistLikelihood.Counts
import all AugistLikelihood.Coupling
import all AugistLikelihood.CouplingDefs
import all AugistLikelihood.Defs
import all AugistLikelihood.DrawDefs
import all AugistLikelihood.Endpoint
import all AugistLikelihood.History
import all AugistLikelihood.HistoryDefs
import all AugistLikelihood.Integral
import all AugistLikelihood.Main
import all AugistLikelihood.Minimal
import all AugistLikelihood.Projective
import all AugistLikelihood.Rational
import all AugistLikelihood.Species
import all AugistLikelihood.Triplet
import all AugistLikelihood.TripletDefs
import all AugistLikelihood.Votes
import all AugistLikelihood.Winner
import all AugistLikelihood.Solution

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
  [("deathTransitionIntegral", ``AugistLikelihood.deathTransitionIntegral),
   ("termBounds", ``AugistLikelihood.termBounds),
   ("countRecursion", ``AugistLikelihood.countRecursion),
   ("countDiagonal", ``AugistLikelihood.countDiagonal),
   ("countRational", ``AugistLikelihood.countRational),
   ("countStochastic", ``AugistLikelihood.countStochastic),
   ("rootCount", ``AugistLikelihood.rootCount),
   ("branchConfigurationMass", ``AugistLikelihood.branchConfigurationMass),
   ("mergeCard", ``AugistLikelihood.mergeCard),
   ("pathCard", ``AugistLikelihood.pathCard),
   ("pathRange", ``AugistLikelihood.pathRange),
   ("pathExpansion", ``AugistLikelihood.pathExpansion),
   ("forwardHistory", ``AugistLikelihood.forwardHistory),
   ("branchValue", ``AugistLikelihood.branchValue),
   ("rootHistory", ``AugistLikelihood.rootHistory),
   ("branchRange", ``AugistLikelihood.branchRange),
   ("geneRange", ``AugistLikelihood.geneRange),
   ("branchExpansion", ``AugistLikelihood.branchExpansion),
   ("speciesTable", ``AugistLikelihood.speciesTable),
   ("speciesRoot", ``AugistLikelihood.speciesRoot),
   ("topologyRational", ``AugistLikelihood.topologyRational),
   ("tripletScore", ``AugistLikelihood.tripletScore),
   ("normalizeProduct", ``AugistLikelihood.normalizeProduct),
   ("scaleWinners", ``AugistLikelihood.scaleWinners),
   ("topologyTieMass", ``AugistLikelihood.topologyTieMass),
   ("minimalState", ``AugistLikelihood.minimalState),
   ("expectRegroup", ``AugistLikelihood.expectRegroup),
   ("expectProduct", ``AugistLikelihood.expectProduct),
   ("groupedReplicateLaw", ``AugistLikelihood.groupedReplicateLaw),
   ("replicateLaw", ``AugistLikelihood.replicateLaw),
   ("replicateMass", ``AugistLikelihood.replicateMass),
   ("reportedMass", ``AugistLikelihood.reportedMass),
   ("winnerLaw", ``AugistLikelihood.winnerLaw),
   ("winnerMass", ``AugistLikelihood.winnerMass),
   ("majorityCompatible", ``AugistLikelihood.majorityCompatible),
   ("interimIdentity", ``AugistLikelihood.interimIdentity),
   ("admissibleMixture", ``AugistLikelihood.admissibleMixture),
   ("attainedInterval", ``AugistLikelihood.attainedInterval),
   ("dualBounds", ``AugistLikelihood.dualBounds),
   ("majorityVote", ``AugistLikelihood.majorityVote),
   ("coupledMarginals", ``AugistLikelihood.coupledMarginals),
   ("independentMajority", ``AugistLikelihood.independentMajority),
   ("layerWitness", ``AugistLikelihood.layerWitness),
   ("sharpMajority", ``AugistLikelihood.sharpMajority)]

meta def solutionResults : List Name :=
  [``AugistLikelihoodChallenge.deathTransitionIntegral,
   ``AugistLikelihoodChallenge.termBounds,
   ``AugistLikelihoodChallenge.countRecursion,
   ``AugistLikelihoodChallenge.countDiagonal,
   ``AugistLikelihoodChallenge.countRational,
   ``AugistLikelihoodChallenge.countStochastic,
   ``AugistLikelihoodChallenge.rootCount,
   ``AugistLikelihoodChallenge.branchConfigurationMass,
   ``AugistLikelihoodChallenge.mergeCard,
   ``AugistLikelihoodChallenge.pathCard,
   ``AugistLikelihoodChallenge.pathRange,
   ``AugistLikelihoodChallenge.pathExpansion,
   ``AugistLikelihoodChallenge.forwardHistory,
   ``AugistLikelihoodChallenge.branchValue,
   ``AugistLikelihoodChallenge.rootHistory,
   ``AugistLikelihoodChallenge.branchRange,
   ``AugistLikelihoodChallenge.geneRange,
   ``AugistLikelihoodChallenge.branchExpansion,
   ``AugistLikelihoodChallenge.speciesTable,
   ``AugistLikelihoodChallenge.speciesRoot,
   ``AugistLikelihoodChallenge.topologyRational,
   ``AugistLikelihoodChallenge.tripletScore,
   ``AugistLikelihoodChallenge.normalizeProduct,
   ``AugistLikelihoodChallenge.scaleWinners,
   ``AugistLikelihoodChallenge.topologyTieMass,
   ``AugistLikelihoodChallenge.minimalState,
   ``AugistLikelihoodChallenge.expectRegroup,
   ``AugistLikelihoodChallenge.expectProduct,
   ``AugistLikelihoodChallenge.groupedReplicateLaw,
   ``AugistLikelihoodChallenge.replicateLaw,
   ``AugistLikelihoodChallenge.replicateMass,
   ``AugistLikelihoodChallenge.reportedMass,
   ``AugistLikelihoodChallenge.winnerLaw,
   ``AugistLikelihoodChallenge.winnerMass,
   ``AugistLikelihoodChallenge.majorityCompatible,
   ``AugistLikelihoodChallenge.interimIdentity,
   ``AugistLikelihoodChallenge.admissibleMixture,
   ``AugistLikelihoodChallenge.attainedInterval,
   ``AugistLikelihoodChallenge.dualBounds,
   ``AugistLikelihoodChallenge.majorityVote,
   ``AugistLikelihoodChallenge.coupledMarginals,
   ``AugistLikelihoodChallenge.independentMajority,
   ``AugistLikelihoodChallenge.layerWitness,
   ``AugistLikelihoodChallenge.sharpMajority]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`AugistLikelihood).isPrefixOf m && m != `AugistLikelihood.Challenge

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
