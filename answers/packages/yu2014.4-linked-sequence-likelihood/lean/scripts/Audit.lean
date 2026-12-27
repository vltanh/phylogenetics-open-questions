module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SequenceML.Certificate
import all SequenceML.Character
import all SequenceML.Columns
import all SequenceML.Common
import all SequenceML.Compress
import all SequenceML.Convolution
import all SequenceML.Core
import all SequenceML.Depth
import all SequenceML.Example
import all SequenceML.Fixture
import all SequenceML.Grid
import all SequenceML.Integrate
import all SequenceML.Mass
import all SequenceML.Merges
import all SequenceML.Network
import all SequenceML.Positive
import all SequenceML.Process
import all SequenceML.Profile
import all SequenceML.Results
import all SequenceML.Root
import all SequenceML.Scale
import all SequenceML.Search
import all SequenceML.Size
import all SequenceML.Spectrum
import all SequenceML.Transform
import all SequenceML.Traverse
import all SequenceML.Trio
import all SequenceML.Variation
import all SequenceML
import all SequenceML.Solution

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
  [("shared_trace", ``SequenceML.Proof.shared_trace),
   ("strand_transfer", ``SequenceML.Proof.strand_transfer),
   ("trace_likelihood", ``SequenceML.Proof.trace_likelihood),
   ("merger_bound", ``SequenceML.Proof.merger_bound),
   ("full_integrals", ``SequenceML.Proof.full_integrals),
   ("hazard_drop", ``SequenceML.Proof.hazard_drop),
   ("segment_weight", ``SequenceML.Proof.segment_weight),
   ("integrate_power", ``SequenceML.Proof.integrate_power),
   ("integrate_spectrum", ``SequenceML.Proof.integrate_spectrum),
   ("spectrum_bound", ``SequenceML.Proof.spectrum_bound),
   ("edge_transfer", ``SequenceML.Proof.edge_transfer),
   ("root_transfer", ``SequenceML.Proof.root_transfer),
   ("linkage", ``SequenceML.Proof.linkage),
   ("settings", ``SequenceML.Proof.settings),
   ("route_transfer", ``SequenceML.Proof.route_transfer),
   ("send_transfer", ``SequenceML.Proof.send_transfer),
   ("vertex_transfer", ``SequenceML.Proof.vertex_transfer),
   ("alignment_polynomial", ``SequenceML.Proof.alignment_polynomial),
   ("sequence_ml", ``SequenceML.Proof.sequence_ml),
   ("normalization", ``SequenceML.Proof.normalization),
   ("network_law", ``SequenceML.Proof.network_law),
   ("column_product", ``SequenceML.Proof.column_product),
   ("profile_bound", ``SequenceML.Proof.profile_bound),
   ("mode_response", ``SequenceML.Proof.mode_response),
   ("compress", ``SequenceML.Proof.compress),
   ("ranked_clock", ``SequenceML.Proof.ranked_clock),
   ("substitution", ``SequenceML.Proof.substitution),
   ("program_score", ``SequenceML.Proof.program_score),
   ("box_bound", ``SequenceML.Proof.box_bound),
   ("upper_certificate", ``SequenceML.Proof.upper_certificate),
   ("closed_maximum", ``SequenceML.Proof.closed_maximum),
   ("global_fit", ``SequenceML.Proof.global_fit),
   ("fit_to_tolerance", ``SequenceML.Proof.fit_to_tolerance),
   ("trio_mixture", ``SequenceML.Proof.trio_mixture),
   ("paired_fit", ``SequenceML.Proof.paired_fit)]

meta def solutionResults : List Name :=
  [``SequenceML.shared_trace,
   ``SequenceML.strand_transfer,
   ``SequenceML.trace_likelihood,
   ``SequenceML.merger_bound,
   ``SequenceML.full_integrals,
   ``SequenceML.hazard_drop,
   ``SequenceML.segment_weight,
   ``SequenceML.integrate_power,
   ``SequenceML.integrate_spectrum,
   ``SequenceML.spectrum_bound,
   ``SequenceML.edge_transfer,
   ``SequenceML.root_transfer,
   ``SequenceML.linkage,
   ``SequenceML.settings,
   ``SequenceML.route_transfer,
   ``SequenceML.send_transfer,
   ``SequenceML.vertex_transfer,
   ``SequenceML.alignment_polynomial,
   ``SequenceML.sequence_ml,
   ``SequenceML.normalization,
   ``SequenceML.network_law,
   ``SequenceML.column_product,
   ``SequenceML.profile_bound,
   ``SequenceML.mode_response,
   ``SequenceML.compress,
   ``SequenceML.ranked_clock,
   ``SequenceML.substitution,
   ``SequenceML.program_score,
   ``SequenceML.box_bound,
   ``SequenceML.upper_certificate,
   ``SequenceML.closed_maximum,
   ``SequenceML.global_fit,
   ``SequenceML.fit_to_tolerance,
   ``SequenceML.trio_mixture,
   ``SequenceML.paired_fit]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`SequenceML).isPrefixOf m && m != `SequenceML.Challenge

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
