module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all OneComponentNormal.Ancestry
import all OneComponentNormal.Basic
import all OneComponentNormal.Boundary
import all OneComponentNormal.CountingDefs
import all OneComponentNormal.Defs
import all OneComponentNormal.Extremal
import all OneComponentNormal.GraphCount
import all OneComponentNormal.GraphDefs
import all OneComponentNormal.GraphFacts
import all OneComponentNormal.GraphIso
import all OneComponentNormal.GraphPaths
import all OneComponentNormal.GraphRead
import all OneComponentNormal.Insert
import all OneComponentNormal.Main
import all OneComponentNormal.MarkProfiles
import all OneComponentNormal.MarkSplit
import all OneComponentNormal.Nodes
import all OneComponentNormal.Normalization
import all OneComponentNormal.Recurrence
import all OneComponentNormal.Relabel
import all OneComponentNormal.Scalar
import all OneComponentNormal.ScalarDP
import all OneComponentNormal.SplitCount
import all OneComponentNormal.Table
import all OneComponentNormal.TableBounds
import all OneComponentNormal.TableDefs
import all OneComponentNormal.Solution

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
  [("normal_iff_no_comparable_equal_marks", ``OneComponentNormal.Core.normal_iff_no_comparable_equal_marks),
   ("canonical_iso_iff_eq", ``OneComponentNormal.Core.canonical_iso_iff_eq),
   ("unique_canonical_representative", ``OneComponentNormal.Core.unique_canonical_representative),
   ("mem_objects_iff", ``OneComponentNormal.Core.mem_objects_iff),
   ("mem_profileObjects_iff", ``OneComponentNormal.Core.mem_profileObjects_iff),
   ("exists_read", ``OneComponentNormal.Network.exists_read),
   ("canonical_read", ``OneComponentNormal.Network.canonical_read),
   ("graph_structure", ``OneComponentNormal.Network.graph_structure),
   ("normal_read_iff", ``OneComponentNormal.Network.normal_read_iff),
   ("iso_iff_root", ``OneComponentNormal.Network.iso_iff_root),
   ("iso_labels", ``OneComponentNormal.Network.iso_labels),
   ("folding_iff", ``OneComponentNormal.Network.folding_iff),
   ("graph_equiv", ``OneComponentNormal.Network.graph_equiv),
   ("graph_count", ``OneComponentNormal.Network.graph_count),
   ("exists_chain_of_one_leaf", ``OneComponentNormal.Core.exists_chain_of_one_leaf),
   ("two_leaves_le_of_reticulation", ``OneComponentNormal.Core.two_leaves_le_of_reticulation),
   ("matches_two_leaves_iff", ``OneComponentNormal.Core.matches_two_leaves_iff),
   ("matches_two_leaves_unique", ``OneComponentNormal.Core.matches_two_leaves_unique),
   ("count_two_leaves", ``OneComponentNormal.Core.count_two_leaves),
   ("extremal_count_formula", ``OneComponentNormal.Core.extremal_count_formula),
   ("graph_extreme", ``OneComponentNormal.Network.graph_extreme),
   ("profileCount_recurrence", ``OneComponentNormal.Core.profileCount_recurrence),
   ("profileCount_relabel", ``OneComponentNormal.Core.profileCount_relabel),
   ("count_eq_scalarCount", ``OneComponentNormal.Core.count_eq_scalarCount),
   ("networkCount_eq_choose_mul", ``OneComponentNormal.Core.networkCount_eq_choose_mul),
   ("card_leafSplits_fiber", ``OneComponentNormal.Core.card_leafSplits_fiber),
   ("decode_encodeMarks", ``OneComponentNormal.Core.decode_encodeMarks),
   ("encode_decodeMarks", ``OneComponentNormal.Core.encode_decodeMarks),
   ("sum_markCodes_apply_card", ``OneComponentNormal.Core.sum_markCodes_apply_card),
   ("scalarCount_recurrence", ``OneComponentNormal.Core.scalarCount_recurrence),
   ("countDP_eq_profileCount", ``OneComponentNormal.Core.countDP_eq_profileCount),
   ("exactCount_eq_count", ``OneComponentNormal.Core.exactCount_eq_count),
   ("networkCountDP_correct", ``OneComponentNormal.Core.networkCountDP_correct),
   ("scalarDP_eq_scalarCount", ``OneComponentNormal.Core.scalarDP_eq_scalarCount),
   ("scalarNetworkCount_correct", ``OneComponentNormal.Core.scalarNetworkCount_correct),
   ("single_factor", ``OneComponentNormal.Core.single_factor),
   ("paired_recurrence", ``OneComponentNormal.Core.paired_recurrence),
   ("table_correct", ``OneComponentNormal.Core.table_correct),
   ("tabulated_correct", ``OneComponentNormal.Core.tabulated_correct),
   ("table_summands", ``OneComponentNormal.Core.table_summands),
   ("single_leaf", ``OneComponentNormal.Core.single_leaf),
   ("two_with_singles", ``OneComponentNormal.Core.two_with_singles),
   ("three_ordinary", ``OneComponentNormal.Core.three_ordinary),
   ("graph_near_extreme", ``OneComponentNormal.Core.graph_near_extreme),
   ("graph_positive", ``OneComponentNormal.Core.graph_positive)]

meta def solutionResults : List Name :=
  [``OneComponentNormalChallenge.normal_iff_no_comparable_equal_marks,
   ``OneComponentNormalChallenge.canonical_iso_iff_eq,
   ``OneComponentNormalChallenge.unique_canonical_representative,
   ``OneComponentNormalChallenge.mem_objects_iff,
   ``OneComponentNormalChallenge.mem_profileObjects_iff,
   ``OneComponentNormalChallenge.exists_read,
   ``OneComponentNormalChallenge.canonical_read,
   ``OneComponentNormalChallenge.graph_structure,
   ``OneComponentNormalChallenge.normal_read_iff,
   ``OneComponentNormalChallenge.iso_iff_root,
   ``OneComponentNormalChallenge.iso_labels,
   ``OneComponentNormalChallenge.folding_iff,
   ``OneComponentNormalChallenge.graph_equiv,
   ``OneComponentNormalChallenge.graph_count,
   ``OneComponentNormalChallenge.exists_chain_of_one_leaf,
   ``OneComponentNormalChallenge.two_leaves_le_of_reticulation,
   ``OneComponentNormalChallenge.matches_two_leaves_iff,
   ``OneComponentNormalChallenge.matches_two_leaves_unique,
   ``OneComponentNormalChallenge.count_two_leaves,
   ``OneComponentNormalChallenge.extremal_count_formula,
   ``OneComponentNormalChallenge.graph_extreme,
   ``OneComponentNormalChallenge.profileCount_recurrence,
   ``OneComponentNormalChallenge.profileCount_relabel,
   ``OneComponentNormalChallenge.count_eq_scalarCount,
   ``OneComponentNormalChallenge.networkCount_eq_choose_mul,
   ``OneComponentNormalChallenge.card_leafSplits_fiber,
   ``OneComponentNormalChallenge.decode_encodeMarks,
   ``OneComponentNormalChallenge.encode_decodeMarks,
   ``OneComponentNormalChallenge.sum_markCodes_apply_card,
   ``OneComponentNormalChallenge.scalarCount_recurrence,
   ``OneComponentNormalChallenge.countDP_eq_profileCount,
   ``OneComponentNormalChallenge.exactCount_eq_count,
   ``OneComponentNormalChallenge.networkCountDP_correct,
   ``OneComponentNormalChallenge.scalarDP_eq_scalarCount,
   ``OneComponentNormalChallenge.scalarNetworkCount_correct,
   ``OneComponentNormalChallenge.single_factor,
   ``OneComponentNormalChallenge.paired_recurrence,
   ``OneComponentNormalChallenge.table_correct,
   ``OneComponentNormalChallenge.tabulated_correct,
   ``OneComponentNormalChallenge.table_summands,
   ``OneComponentNormalChallenge.single_leaf,
   ``OneComponentNormalChallenge.two_with_singles,
   ``OneComponentNormalChallenge.three_ordinary,
   ``OneComponentNormalChallenge.graph_near_extreme,
   ``OneComponentNormalChallenge.graph_positive]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`OneComponentNormal).isPrefixOf m && m != `OneComponentNormal.Challenge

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
