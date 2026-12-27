module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all FullTreeClosure.Cherry
import all FullTreeClosure.CircuitDefs
import all FullTreeClosure.CircuitProfile
import all FullTreeClosure.Column
import all FullTreeClosure.Cover
import all FullTreeClosure.CubicDefs
import all FullTreeClosure.Cycles
import all FullTreeClosure.Gap
import all FullTreeClosure.Layout
import all FullTreeClosure.Mandatory
import all FullTreeClosure.Marks
import all FullTreeClosure.Model
import all FullTreeClosure.NetworkDefs
import all FullTreeClosure.OrderDefs
import all FullTreeClosure.Pair
import all FullTreeClosure.Plant
import all FullTreeClosure.Plus
import all FullTreeClosure.Recognize
import all FullTreeClosure.Retain
import all FullTreeClosure.RootedTree
import all FullTreeClosure.Semantic
import all FullTreeClosure.Shallow
import all FullTreeClosure.Sound
import all FullTreeClosure.Traps
import all FullTreeClosure.Tree
import all FullTreeClosure.TreeBound
import all FullTreeClosure.TreeDefs
import all FullTreeClosure.Vertices
import all FullTreeClosure.Solution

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
  [("least_iff_unique", ``FullTreeClosureDraft.Proof.least_iff_unique),
   ("profile_network", ``FullTreeClosureDraft.Proof.profile_network),
   ("profile_shallow", ``FullTreeClosureDraft.Proof.profile_shallow),
   ("network_recognition", ``FullTreeClosureDraft.Proof.network_recognition),
   ("classical_iff_plus", ``FullTreeClosureDraft.Proof.classical_iff_plus),
   ("represents_iff", ``FullTreeClosureDraft.Proof.represents_iff),
   ("masks_iff", ``FullTreeClosureDraft.Proof.masks_iff),
   ("column_bound", ``FullTreeClosureDraft.Proof.column_bound),
   ("wide_label_requires_nontrivial_incoming", ``FullTreeClosureDraft.Proof.wide_label_requires_nontrivial_incoming),
   ("closure_from_full_masks", ``FullTreeClosureDraft.Proof.closure_from_full_masks),
   ("forced_comparisons", ``FullTreeClosureDraft.Proof.forced_comparisons),
   ("decode_circuit", ``FullTreeClosureDraft.Proof.decode_circuit),
   ("encode_circuit", ``FullTreeClosureDraft.Proof.encode_circuit),
   ("circuit_shallow", ``FullTreeClosureDraft.Proof.circuit_shallow),
   ("circuit_antisymm", ``FullTreeClosureDraft.Proof.circuit_antisymm),
   ("circuit_disjoint", ``FullTreeClosureDraft.Proof.circuit_disjoint),
   ("cover_lower", ``FullTreeClosureDraft.Proof.cover_lower),
   ("cover_upper", ``FullTreeClosureDraft.Proof.cover_upper),
   ("cubic_reduction", ``FullTreeClosureDraft.Proof.cubic_reduction),
   ("full_cubic", ``FullTreeClosureDraft.Proof.full_cubic),
   ("cover_gap", ``FullTreeClosureDraft.Proof.cover_gap),
   ("circuit_approx", ``FullTreeClosureDraft.Proof.circuit_approx),
   ("cubic_approx", ``FullTreeClosureDraft.Proof.cubic_approx),
   ("full_tree_generator_lower_bound", ``FullTreeClosureDraft.Proof.full_tree_generator_lower_bound),
   ("full_tree_generator_exists", ``FullTreeClosureDraft.Proof.full_tree_generator_exists),
   ("tree_minimum", ``FullTreeClosureDraft.Proof.tree_minimum),
   ("rooted_tree_minimum", ``FullTreeClosureDraft.Proof.rooted_tree_minimum),
   ("pair_cluster_generator_lower_bound", ``FullTreeClosureDraft.Proof.pair_cluster_generator_lower_bound),
   ("pair_cluster_generator_exists", ``FullTreeClosureDraft.Proof.pair_cluster_generator_exists),
   ("pair_minimum", ``FullTreeClosureDraft.Proof.pair_minimum)]

meta def solutionResults : List Name :=
  [``FullTreeClosureDraft.least_iff_unique,
   ``FullTreeClosureDraft.profile_network,
   ``FullTreeClosureDraft.profile_shallow,
   ``FullTreeClosureDraft.network_recognition,
   ``FullTreeClosureDraft.classical_iff_plus,
   ``FullTreeClosureDraft.represents_iff,
   ``FullTreeClosureDraft.masks_iff,
   ``FullTreeClosureDraft.column_bound,
   ``FullTreeClosureDraft.wide_label_requires_nontrivial_incoming,
   ``FullTreeClosureDraft.closure_from_full_masks,
   ``FullTreeClosureDraft.forced_comparisons,
   ``FullTreeClosureDraft.decode_circuit,
   ``FullTreeClosureDraft.encode_circuit,
   ``FullTreeClosureDraft.circuit_shallow,
   ``FullTreeClosureDraft.circuit_antisymm,
   ``FullTreeClosureDraft.circuit_disjoint,
   ``FullTreeClosureDraft.cover_lower,
   ``FullTreeClosureDraft.cover_upper,
   ``FullTreeClosureDraft.cubic_reduction,
   ``FullTreeClosureDraft.full_cubic,
   ``FullTreeClosureDraft.cover_gap,
   ``FullTreeClosureDraft.circuit_approx,
   ``FullTreeClosureDraft.cubic_approx,
   ``FullTreeClosureDraft.full_tree_generator_lower_bound,
   ``FullTreeClosureDraft.full_tree_generator_exists,
   ``FullTreeClosureDraft.tree_minimum,
   ``FullTreeClosureDraft.rooted_tree_minimum,
   ``FullTreeClosureDraft.pair_cluster_generator_lower_bound,
   ``FullTreeClosureDraft.pair_cluster_generator_exists,
   ``FullTreeClosureDraft.pair_minimum]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`FullTreeClosure).isPrefixOf m && m != `FullTreeClosure.Challenge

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

/-- The numbered results that the proof of `root` uses: those reached from it through constants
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

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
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
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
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
