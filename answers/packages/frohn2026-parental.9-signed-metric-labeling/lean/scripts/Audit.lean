module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SignedParsimony.Balance
import all SignedParsimony.Binary
import all SignedParsimony.Branch
import all SignedParsimony.Components
import all SignedParsimony.Cover
import all SignedParsimony.Defs
import all SignedParsimony.HybridTerms
import all SignedParsimony.Ledger
import all SignedParsimony.Main
import all SignedParsimony.Metric
import all SignedParsimony.Pairs
import all SignedParsimony.Paths
import all SignedParsimony.Pieces
import all SignedParsimony.Program
import all SignedParsimony.ProgramDefs
import all SignedParsimony.Routes
import all SignedParsimony.Shape
import all SignedParsimony.Signed
import all SignedParsimony.Signs
import all SignedParsimony.Size
import all SignedParsimony.Slack
import all SignedParsimony.SplitDefs
import all SignedParsimony.Square
import all SignedParsimony.StructureDefs
import all SignedParsimony.Subdivision
import all SignedParsimony.Submodular
import all SignedParsimony.Tables
import all SignedParsimony.TernaryDefs
import all SignedParsimony.Topology
import all SignedParsimony.TreeTerms
import all SignedParsimony.Uniform
import all SignedParsimony.UniformDefs
import all SignedParsimony.Weights
import all SignedParsimony.Solution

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

/-- Declarations corresponding to numbered results in the paper. -/
meta def paperResults : List (String × Name) :=
  [("positive_switch", ``SignedParsimony.positive_switch),
   ("balanced_iff_metric_representation", ``SignedParsimony.balanced_iff_metric_representation),
   ("binary_boundary_table", ``SignedParsimony.binary_boundary_table),
   ("branch_on_vertices", ``SignedParsimony.branch_on_vertices),
   ("branch_on_balance_deletion", ``SignedParsimony.branch_on_balance_deletion),
   ("ternary_representation", ``SignedParsimony.ternary_representation),
   ("metric_extension", ``SignedParsimony.metric_extension),
   ("metric_projection", ``SignedParsimony.metric_projection),
   ("tree_child_nonempty", ``SignedParsimony.tree_child_nonempty),
   ("disjoint_balance", ``SignedParsimony.disjoint_balance),
   ("normal_unbalanced", ``SignedParsimony.normal_unbalanced),
   ("common_tables", ``SignedParsimony.common_tables),
   ("table_shape", ``SignedParsimony.table_shape),
   ("binary_signed_exact", ``SignedParsimony.binary_signed_exact),
   ("binary_budget", ``SignedParsimony.binary_budget),
   ("balance_rules", ``SignedParsimony.balance_rules),
   ("negative_pairs_matching", ``SignedParsimony.negative_pairs_matching),
   ("uniform_size", ``SignedParsimony.uniform_size),
   ("deletion_subdivision", ``SignedParsimony.deletion_subdivision),
   ("exact_boundary_tables", ``SignedParsimony.exact_boundary_tables),
   ("uniform_extension", ``SignedParsimony.uniform_extension),
   ("uniform_projection", ``SignedParsimony.uniform_projection),
   ("uniform_additive", ``SignedParsimony.uniform_additive),
   ("uniform_budget", ``SignedParsimony.uniform_budget),
   ("uniform_optimum", ``SignedParsimony.uniform_optimum)]

meta def solutionResults : List Name :=
  [``SignedParsimonyChallenge.exact_boundary_tables,
   ``SignedParsimonyChallenge.binary_boundary_table,
   ``SignedParsimonyChallenge.binary_signed_exact,
   ``SignedParsimonyChallenge.balanced_iff_metric_representation,
   ``SignedParsimonyChallenge.branch_on_balance_deletion,
   ``SignedParsimonyChallenge.negative_pairs_matching,
   ``SignedParsimonyChallenge.normal_unbalanced,
   ``SignedParsimonyChallenge.tree_child_nonempty,
   ``SignedParsimonyChallenge.metric_extension,
   ``SignedParsimonyChallenge.metric_projection,
   ``SignedParsimonyChallenge.uniform_extension,
   ``SignedParsimonyChallenge.uniform_projection,
   ``SignedParsimonyChallenge.uniform_additive,
   ``SignedParsimonyChallenge.uniform_budget,
   ``SignedParsimonyChallenge.uniform_optimum,
   ``SignedParsimonyChallenge.uniform_size,
   ``SignedParsimonyChallenge.common_tables,
   ``SignedParsimonyChallenge.table_shape,
   ``SignedParsimonyChallenge.binary_budget,
   ``SignedParsimonyChallenge.balance_rules,
   ``SignedParsimonyChallenge.disjoint_balance,
   ``SignedParsimonyChallenge.positive_switch,
   ``SignedParsimonyChallenge.ternary_representation,
   ``SignedParsimonyChallenge.branch_on_vertices,
   ``SignedParsimonyChallenge.deletion_subdivision]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`SignedParsimony).isPrefixOf m && m != `SignedParsimony.Challenge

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
  -- Record each result label and the statements it uses.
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
