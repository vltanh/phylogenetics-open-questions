module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SparseHomoplasy.Compare
import all SparseHomoplasy.Cycle
import all SparseHomoplasy.Defs
import all SparseHomoplasy.Fan
import all SparseHomoplasy.Main
import all SparseHomoplasy.Origins
import all SparseHomoplasy.Pair
import all SparseHomoplasy.Paths
import all SparseHomoplasy.Procedure
import all SparseHomoplasy.Recovery
import all SparseHomoplasy.Reduction
import all SparseHomoplasy.Robust
import all SparseHomoplasy.Sharp
import all SparseHomoplasy.Stage
import all SparseHomoplasy.Star
import all SparseHomoplasy.Time
import all SparseHomoplasy.Topology
import all SparseHomoplasy.Trees
import all SparseHomoplasy
import all SparseHomoplasy.Solution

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
  [("clock_structure", ``SparseHomoplasy.Proof.clock_structure),
   ("literal_walk", ``SparseHomoplasy.Proof.literal_walk),
   ("reverse_repeats", ``SparseHomoplasy.Proof.reverse_repeats),
   ("clean_ambiguity", ``SparseHomoplasy.Proof.clean_ambiguity),
   ("clean_pattern", ``SparseHomoplasy.Proof.clean_pattern),
   ("clean_sparse", ``SparseHomoplasy.Proof.clean_sparse),
   ("robust_merge", ``SparseHomoplasy.Proof.robust_merge),
   ("robust_step", ``SparseHomoplasy.Proof.robust_step),
   ("pair_unique", ``SparseHomoplasy.Proof.pair_unique),
   ("size_bound", ``SparseHomoplasy.Proof.size_bound),
   ("clean_topology", ``SparseHomoplasy.Proof.clean_topology),
   ("retained_witnesses", ``SparseHomoplasy.Proof.retained_witnesses),
   ("common_clean_topology", ``SparseHomoplasy.Proof.common_clean_topology),
   ("frequent_clean_panel", ``SparseHomoplasy.Proof.frequent_clean_panel),
   ("native_frequent", ``SparseHomoplasy.Proof.native_frequent),
   ("normal_child_fan", ``SparseHomoplasy.Proof.normal_child_fan),
   ("certified_states", ``SparseHomoplasy.Proof.certified_states),
   ("full_fan_recovery", ``SparseHomoplasy.Proof.full_fan_recovery),
   ("same_realized", ``SparseHomoplasy.Proof.same_realized),
   ("native_recovery", ``SparseHomoplasy.Proof.native_recovery),
   ("tree_ambiguity", ``SparseHomoplasy.Proof.tree_ambiguity),
   ("sharp_witness_topology", ``SparseHomoplasy.Proof.sharp_witness_topology),
   ("sharp_alignment", ``SparseHomoplasy.Proof.sharp_alignment),
   ("sharp_fan", ``SparseHomoplasy.Proof.sharp_fan)]

meta def solutionResults : List Name :=
  [``SparseHomoplasyChallenge.clock_structure,
   ``SparseHomoplasyChallenge.literal_walk,
   ``SparseHomoplasyChallenge.reverse_repeats,
   ``SparseHomoplasyChallenge.clean_ambiguity,
   ``SparseHomoplasyChallenge.clean_pattern,
   ``SparseHomoplasyChallenge.clean_sparse,
   ``SparseHomoplasyChallenge.robust_merge,
   ``SparseHomoplasyChallenge.robust_step,
   ``SparseHomoplasyChallenge.pair_unique,
   ``SparseHomoplasyChallenge.size_bound,
   ``SparseHomoplasyChallenge.clean_topology,
   ``SparseHomoplasyChallenge.retained_witnesses,
   ``SparseHomoplasyChallenge.common_clean_topology,
   ``SparseHomoplasyChallenge.frequent_clean_panel,
   ``SparseHomoplasyChallenge.native_frequent,
   ``SparseHomoplasyChallenge.normal_child_fan,
   ``SparseHomoplasyChallenge.certified_states,
   ``SparseHomoplasyChallenge.full_fan_recovery,
   ``SparseHomoplasyChallenge.same_realized,
   ``SparseHomoplasyChallenge.native_recovery,
   ``SparseHomoplasyChallenge.tree_ambiguity,
   ``SparseHomoplasyChallenge.sharp_witness_topology,
   ``SparseHomoplasyChallenge.sharp_alignment,
   ``SparseHomoplasyChallenge.sharp_fan]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`SparseHomoplasy).isPrefixOf m && m != `SparseHomoplasy.Challenge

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
