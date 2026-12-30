module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all OrientedBlocks.Calibrate
import all OrientedBlocks.Clocks
import all OrientedBlocks.Continuity
import all OrientedBlocks.Contrast
import all OrientedBlocks.Cross
import all OrientedBlocks.CrossDefs
import all OrientedBlocks.Cuts
import all OrientedBlocks.CycleSquare
import all OrientedBlocks.Deconvolve
import all OrientedBlocks.Defs
import all OrientedBlocks.Estimation
import all OrientedBlocks.Events
import all OrientedBlocks.Fit
import all OrientedBlocks.FitDefs
import all OrientedBlocks.ForwardDefs
import all OrientedBlocks.FullInverse
import all OrientedBlocks.Identify
import all OrientedBlocks.Informative
import all OrientedBlocks.InverseDefs
import all OrientedBlocks.Kernel
import all OrientedBlocks.Length
import all OrientedBlocks.Letters
import all OrientedBlocks.Minimal
import all OrientedBlocks.Pgf
import all OrientedBlocks.PgfDefs
import all OrientedBlocks.Phases
import all OrientedBlocks.Private
import all OrientedBlocks.Recurrence
import all OrientedBlocks.Relation
import all OrientedBlocks.Results
import all OrientedBlocks.Rigidity
import all OrientedBlocks.Separate
import all OrientedBlocks.SharedMass
import all OrientedBlocks.Slice
import all OrientedBlocks.Square
import all OrientedBlocks.SquareDefs
import all OrientedBlocks.Stages
import all OrientedBlocks.SumLength
import all OrientedBlocks.TimeDefs
import all OrientedBlocks.Variation
import all OrientedBlocks.WordDefs
import all OrientedBlocks.WordSums
import all OrientedBlocks.Solution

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
  [("pulley", ``OrientedBlocks.pulley),
   ("repeat_sum", ``OrientedBlocks.repeat_sum),
   ("likelihood_prob", ``OrientedBlocks.likelihood_prob),
   ("length_pgf", ``OrientedBlocks.length_pgf),
   ("recover_kernel", ``OrientedBlocks.recover_kernel),
   ("identify_cycle", ``OrientedBlocks.identify_cycle),
   ("pair_mixture", ``OrientedBlocks.pair_mixture),
   ("minimal_pair_mixture", ``OrientedBlocks.minimal_pair_mixture),
   ("identify_letters", ``OrientedBlocks.identify_letters),
   ("deviation_slice", ``OrientedBlocks.deviation_slice),
   ("informative_transfer", ``OrientedBlocks.informative_transfer),
   ("private_proportion", ``OrientedBlocks.private_proportion),
   ("identify_inserts", ``OrientedBlocks.identify_inserts),
   ("full_identification", ``OrientedBlocks.full_identification),
   ("recover_fraction", ``OrientedBlocks.recover_fraction),
   ("free_clocks", ``OrientedBlocks.free_clocks),
   ("eigen_calibration", ``OrientedBlocks.eigen_calibration),
   ("reset_calibration", ``OrientedBlocks.reset_calibration),
   ("calibrated_identification", ``OrientedBlocks.calibrated_identification),
   ("cancel_insertion", ``OrientedBlocks.cancel_insertion),
   ("equal_survivals", ``OrientedBlocks.equal_survivals),
   ("shift_rigidity", ``OrientedBlocks.shift_rigidity),
   ("unequal_identification", ``OrientedBlocks.unequal_identification),
   ("unequal_branch_identifiability", ``OrientedBlocks.unequal_branch_identifiability),
   ("support_separated_identifiability", ``OrientedBlocks.support_separated_identifiability),
   ("phased_from_solution", ``OrientedBlocks.phased_from_solution),
   ("phased_unique", ``OrientedBlocks.phased_unique),
   ("phased_forward", ``OrientedBlocks.phased_forward),
   ("directed_phases", ``OrientedBlocks.directed_phases),
   ("compact_estimation", ``OrientedBlocks.compact_estimation)]

meta def solutionResults : List Name :=
  [``OrientedBlocksChallenge.pulley,
   ``OrientedBlocksChallenge.repeat_sum,
   ``OrientedBlocksChallenge.likelihood_prob,
   ``OrientedBlocksChallenge.length_pgf,
   ``OrientedBlocksChallenge.recover_kernel,
   ``OrientedBlocksChallenge.identify_cycle,
   ``OrientedBlocksChallenge.pair_mixture,
   ``OrientedBlocksChallenge.minimal_pair_mixture,
   ``OrientedBlocksChallenge.identify_letters,
   ``OrientedBlocksChallenge.deviation_slice,
   ``OrientedBlocksChallenge.informative_transfer,
   ``OrientedBlocksChallenge.private_proportion,
   ``OrientedBlocksChallenge.identify_inserts,
   ``OrientedBlocksChallenge.full_identification,
   ``OrientedBlocksChallenge.recover_fraction,
   ``OrientedBlocksChallenge.free_clocks,
   ``OrientedBlocksChallenge.eigen_calibration,
   ``OrientedBlocksChallenge.reset_calibration,
   ``OrientedBlocksChallenge.calibrated_identification,
   ``OrientedBlocksChallenge.cancel_insertion,
   ``OrientedBlocksChallenge.equal_survivals,
   ``OrientedBlocksChallenge.shift_rigidity,
   ``OrientedBlocksChallenge.unequal_identification,
   ``OrientedBlocksChallenge.unequal_branch_identifiability,
   ``OrientedBlocksChallenge.support_separated_identifiability,
   ``OrientedBlocksChallenge.phased_from_solution,
   ``OrientedBlocksChallenge.phased_unique,
   ``OrientedBlocksChallenge.phased_forward,
   ``OrientedBlocksChallenge.directed_phases,
   ``OrientedBlocksChallenge.compact_estimation]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`OrientedBlocks).isPrefixOf m && m != `OrientedBlocks.Challenge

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
