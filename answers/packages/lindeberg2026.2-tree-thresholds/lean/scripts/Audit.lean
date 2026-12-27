module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all TreeThresholds.Balls
import all TreeThresholds.Binarize
import all TreeThresholds.Binary
import all TreeThresholds.BinaryDefs
import all TreeThresholds.Build
import all TreeThresholds.Canonical
import all TreeThresholds.Census
import all TreeThresholds.Clusters
import all TreeThresholds.Complete
import all TreeThresholds.Core
import all TreeThresholds.CoverDefs
import all TreeThresholds.DelayGraph
import all TreeThresholds.DelayWitness
import all TreeThresholds.DiagramDefs
import all TreeThresholds.Distance
import all TreeThresholds.Expansion
import all TreeThresholds.Fire
import all TreeThresholds.Fork
import all TreeThresholds.Height
import all TreeThresholds.HeightDefs
import all TreeThresholds.Heredity
import all TreeThresholds.Hierarchy
import all TreeThresholds.HornDefs
import all TreeThresholds.Intervals
import all TreeThresholds.Merge
import all TreeThresholds.Model
import all TreeThresholds.Obstruction
import all TreeThresholds.ObstructionDefs
import all TreeThresholds.Optimum
import all TreeThresholds.PairDefs
import all TreeThresholds.Pairs
import all TreeThresholds.Parents
import all TreeThresholds.Project
import all TreeThresholds.Saturate
import all TreeThresholds.Shift
import all TreeThresholds.Spectrum
import all TreeThresholds.SpectrumDefs
import all TreeThresholds.Static
import all TreeThresholds.TableDefs
import all TreeThresholds.TreeBuild
import all TreeThresholds.TreeDescend
import all TreeThresholds.Trees
import all TreeThresholds.Unique
import all TreeThresholds.Solution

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
  [("residual_tests", ``TreeThresholdsDraft.Proof.residual_tests),
   ("tuple_profile", ``TreeThresholdsDraft.Proof.tuple_profile),
   ("unique_iff_least", ``TreeThresholdsDraft.Proof.unique_iff_least),
   ("local_criterion", ``TreeThresholdsDraft.Proof.local_criterion),
   ("class_criterion", ``TreeThresholdsDraft.Proof.class_criterion),
   ("family_criterion", ``TreeThresholdsDraft.Proof.family_criterion),
   ("spectrum_criterion", ``TreeThresholdsDraft.Proof.spectrum_criterion),
   ("spectrum_bound", ``TreeThresholdsDraft.Proof.spectrum_bound),
   ("complete_query", ``TreeThresholdsDraft.Proof.complete_query),
   ("simulation_primitive", ``TreeThresholdsDraft.Proof.simulation_primitive),
   ("delayed_iff", ``TreeThresholdsDraft.Proof.delayed_iff),
   ("no_uniform_test", ``TreeThresholdsDraft.Proof.no_uniform_test),
   ("no_computable_bound", ``TreeThresholdsDraft.Proof.no_computable_bound),
   ("bounded_projection", ``TreeThresholdsDraft.Proof.bounded_projection),
   ("build_network", ``TreeThresholdsDraft.Proof.build_network),
   ("branch_criterion", ``TreeThresholdsDraft.Proof.branch_criterion),
   ("table_criterion", ``TreeThresholdsDraft.Proof.table_criterion),
   ("limited_criterion", ``TreeThresholdsDraft.Proof.limited_criterion),
   ("canonical_cover", ``TreeThresholdsDraft.Proof.canonical_cover),
   ("independent_covers", ``TreeThresholdsDraft.Proof.independent_covers),
   ("binary_size", ``TreeThresholdsDraft.Proof.binary_size),
   ("binary_criterion", ``TreeThresholdsDraft.Proof.binary_criterion),
   ("binary_static", ``TreeThresholdsDraft.Proof.binary_static),
   ("pair_table", ``TreeThresholdsDraft.Proof.pair_table),
   ("binary_pairs", ``TreeThresholdsDraft.Proof.binary_pairs),
   ("binary_lower", ``TreeThresholdsDraft.Proof.binary_lower),
   ("binary_optimum", ``TreeThresholdsDraft.Proof.binary_optimum),
   ("quadratic_bound", ``TreeThresholdsDraft.Proof.quadratic_bound),
   ("sharp_binary", ``TreeThresholdsDraft.Proof.sharp_binary),
   ("lca_comparisons", ``TreeThresholdsDraft.Proof.lca_comparisons),
   ("thresholds_equivalent_to_distances", ``TreeThresholdsDraft.Proof.thresholds_equivalent_to_distances),
   ("tree_equivalent_to_distances", ``TreeThresholdsDraft.Proof.tree_equivalent_to_distances),
   ("nonrecursive_tree_criterion", ``TreeThresholdsDraft.Proof.nonrecursive_tree_criterion),
   ("final_round", ``TreeThresholdsDraft.Proof.final_round),
   ("saturation_decides", ``TreeThresholdsDraft.Proof.saturation_decides),
   ("least_threshold_model", ``TreeThresholdsDraft.Proof.least_threshold_model),
   ("greatest_bounded_ultrametric", ``TreeThresholdsDraft.Proof.greatest_bounded_ultrametric),
   ("tree_by_saturation", ``TreeThresholdsDraft.Proof.tree_by_saturation),
   ("tree_graph_iff", ``TreeThresholdsDraft.Proof.tree_graph_iff),
   ("saturation_trees", ``TreeThresholdsDraft.Proof.saturation_trees),
   ("lower_greatest", ``TreeThresholdsDraft.Proof.lower_greatest),
   ("minimum_height_from_greatest", ``TreeThresholdsDraft.Proof.minimum_height_from_greatest),
   ("height_rank", ``TreeThresholdsDraft.Proof.height_rank),
   ("singleton_height", ``TreeThresholdsDraft.Proof.singleton_height),
   ("one_pass", ``TreeThresholdsDraft.Proof.one_pass)]

meta def solutionResults : List Name :=
  [``TreeThresholdsDraft.residual_tests,
   ``TreeThresholdsDraft.tuple_profile,
   ``TreeThresholdsDraft.unique_iff_least,
   ``TreeThresholdsDraft.local_criterion,
   ``TreeThresholdsDraft.class_criterion,
   ``TreeThresholdsDraft.family_criterion,
   ``TreeThresholdsDraft.spectrum_criterion,
   ``TreeThresholdsDraft.spectrum_bound,
   ``TreeThresholdsDraft.complete_query,
   ``TreeThresholdsDraft.simulation_primitive,
   ``TreeThresholdsDraft.delayed_iff,
   ``TreeThresholdsDraft.no_uniform_test,
   ``TreeThresholdsDraft.no_computable_bound,
   ``TreeThresholdsDraft.bounded_projection,
   ``TreeThresholdsDraft.build_network,
   ``TreeThresholdsDraft.branch_criterion,
   ``TreeThresholdsDraft.table_criterion,
   ``TreeThresholdsDraft.limited_criterion,
   ``TreeThresholdsDraft.canonical_cover,
   ``TreeThresholdsDraft.independent_covers,
   ``TreeThresholdsDraft.binary_size,
   ``TreeThresholdsDraft.binary_criterion,
   ``TreeThresholdsDraft.binary_static,
   ``TreeThresholdsDraft.pair_table,
   ``TreeThresholdsDraft.binary_pairs,
   ``TreeThresholdsDraft.binary_lower,
   ``TreeThresholdsDraft.binary_optimum,
   ``TreeThresholdsDraft.quadratic_bound,
   ``TreeThresholdsDraft.sharp_binary,
   ``TreeThresholdsDraft.lca_comparisons,
   ``TreeThresholdsDraft.thresholds_equivalent_to_distances,
   ``TreeThresholdsDraft.tree_equivalent_to_distances,
   ``TreeThresholdsDraft.nonrecursive_tree_criterion,
   ``TreeThresholdsDraft.final_round,
   ``TreeThresholdsDraft.saturation_decides,
   ``TreeThresholdsDraft.least_threshold_model,
   ``TreeThresholdsDraft.greatest_bounded_ultrametric,
   ``TreeThresholdsDraft.tree_by_saturation,
   ``TreeThresholdsDraft.tree_graph_iff,
   ``TreeThresholdsDraft.saturation_trees,
   ``TreeThresholdsDraft.lower_greatest,
   ``TreeThresholdsDraft.minimum_height_from_greatest,
   ``TreeThresholdsDraft.height_rank,
   ``TreeThresholdsDraft.singleton_height,
   ``TreeThresholdsDraft.one_pass]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`TreeThresholds).isPrefixOf m && m != `TreeThresholds.Challenge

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
