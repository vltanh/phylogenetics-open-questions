module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all MulticopyScoring.Adjacent
import all MulticopyScoring.Classes
import all MulticopyScoring.Coverage
import all MulticopyScoring.Events
import all MulticopyScoring.Exterior
import all MulticopyScoring.GuideDefs
import all MulticopyScoring.Guides
import all MulticopyScoring.Model
import all MulticopyScoring.Prune
import all MulticopyScoring.Search
import all MulticopyScoring.SearchDefs
import all MulticopyScoring.Symmetry
import all MulticopyScoring.TreeDefs
import all MulticopyScoring.Solution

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
  [("interior_adjacent_occurrences", ``MulticopyScoring.interior_adjacent_occurrences),
   ("descendant_signed_coefficient", ``MulticopyScoring.descendant_signed_coefficient),
   ("descendant_colored_sum", ``MulticopyScoring.descendant_colored_sum),
   ("correction_count", ``MulticopyScoring.correction_count),
   ("adjacent_count", ``MulticopyScoring.adjacent_count),
   ("sparse_events", ``MulticopyScoring.sparse_events),
   ("signed_identity", ``MulticopyScoring.signed_identity),
   ("inside_exact", ``MulticopyScoring.inside_exact),
   ("tag_cardinality_test", ``MulticopyScoring.tag_cardinality_test),
   ("valid_iff_checked", ``MulticopyScoring.valid_iff_checked),
   ("exterior_pairwise_disjoint", ``MulticopyScoring.exterior_pairwise_disjoint),
   ("exterior_color_pass", ``MulticopyScoring.exterior_color_pass),
   ("exterior_safe", ``MulticopyScoring.exterior_safe),
   ("class_distinct", ``MulticopyScoring.class_distinct),
   ("local_classes", ``MulticopyScoring.local_classes),
   ("unbalanced_weight_equivalence", ``MulticopyScoring.unbalanced_weight_equivalence),
   ("doubled_weight", ``MulticopyScoring.doubled_weight),
   ("batch_exact", ``MulticopyScoring.batch_exact),
   ("forest_exact", ``MulticopyScoring.forest_exact),
   ("permute_weight", ``MulticopyScoring.permute_weight),
   ("permute_forest", ``MulticopyScoring.permute_forest),
   ("pruned_names", ``MulticopyScoring.pruned_names),
   ("pruned_proper", ``MulticopyScoring.pruned_proper),
   ("complete_guide", ``MulticopyScoring.complete_guide),
   ("guide_transition", ``MulticopyScoring.guide_transition),
   ("generated_transition", ``MulticopyScoring.generated_transition),
   ("candidate_count", ``MulticopyScoring.candidate_count),
   ("transfer_optimality", ``MulticopyScoring.transfer_optimality),
   ("optimal_search", ``MulticopyScoring.optimal_search),
   ("packed_optimal", ``MulticopyScoring.packed_optimal),
   ("doubled_score", ``MulticopyScoring.doubled_score),
   ("native_optimal", ``MulticopyScoring.native_optimal),
   ("missed_classes", ``MulticopyScoring.missed_classes),
   ("recover", ``MulticopyScoring.recover),
   ("seed_success_bound", ``MulticopyScoring.seed_success_bound),
   ("independent_miss", ``MulticopyScoring.independent_miss),
   ("coverage_bound", ``MulticopyScoring.coverage_bound)]

meta def solutionResults : List Name :=
  [``MulticopyScoringDraft.interior_adjacent_occurrences,
   ``MulticopyScoringDraft.descendant_signed_coefficient,
   ``MulticopyScoringDraft.descendant_colored_sum,
   ``MulticopyScoringDraft.correction_count,
   ``MulticopyScoringDraft.adjacent_count,
   ``MulticopyScoringDraft.sparse_events,
   ``MulticopyScoringDraft.signed_identity,
   ``MulticopyScoringDraft.inside_exact,
   ``MulticopyScoringDraft.tag_cardinality_test,
   ``MulticopyScoringDraft.valid_iff_checked,
   ``MulticopyScoringDraft.exterior_pairwise_disjoint,
   ``MulticopyScoringDraft.exterior_color_pass,
   ``MulticopyScoringDraft.exterior_safe,
   ``MulticopyScoringDraft.class_distinct,
   ``MulticopyScoringDraft.local_classes,
   ``MulticopyScoringDraft.unbalanced_weight_equivalence,
   ``MulticopyScoringDraft.doubled_weight,
   ``MulticopyScoringDraft.batch_exact,
   ``MulticopyScoringDraft.forest_exact,
   ``MulticopyScoringDraft.permute_weight,
   ``MulticopyScoringDraft.permute_forest,
   ``MulticopyScoringDraft.pruned_names,
   ``MulticopyScoringDraft.pruned_proper,
   ``MulticopyScoringDraft.complete_guide,
   ``MulticopyScoringDraft.guide_transition,
   ``MulticopyScoringDraft.generated_transition,
   ``MulticopyScoringDraft.candidate_count,
   ``MulticopyScoringDraft.transfer_optimality,
   ``MulticopyScoringDraft.optimal_search,
   ``MulticopyScoringDraft.packed_optimal,
   ``MulticopyScoringDraft.doubled_score,
   ``MulticopyScoringDraft.native_optimal,
   ``MulticopyScoringDraft.missed_classes,
   ``MulticopyScoringDraft.recover,
   ``MulticopyScoringDraft.seed_success_bound,
   ``MulticopyScoringDraft.independent_miss,
   ``MulticopyScoringDraft.coverage_bound]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`MulticopyScoring).isPrefixOf m && m != `MulticopyScoring.Challenge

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
