import Lean.Elab.Command
import Lean.DocString
import DatedProjection.Defs
import DatedProjection.Heights
import DatedProjection.Selection
import DatedProjection.Projection
import DatedProjection.Geometry
import DatedProjection.Solution

/-! Run the declaration and target axiom audit with lake env lean scripts/Audit.lean. -/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
def paperResults : List (String × Name) :=
  [("Theorem 1", ``DatedProjection.dated_diagonal),
   ("Theorem 1", ``DatedProjection.dated_off_diagonal),
   ("Theorem 1", ``DatedProjection.dated_feasible),
   ("Theorem 1", ``DatedProjection.dated_extensive),
   ("Theorem 1", ``DatedProjection.dated_isTimeTree),
   ("Theorem 1", ``DatedProjection.dated_fixed_iff),
   ("Theorem 1", ``DatedProjection.dated_idempotent),
   ("Theorem 1", ``DatedProjection.dated_composition),
   ("Theorem 1", ``DatedProjection.dated_commute),
   ("Theorem 1", ``DatedProjection.dated_cutoff),
   ("Theorem 1", ``DatedProjection.dated_monotone),
   ("Theorem 1", ``DatedProjection.selection_sq_le),
   ("Theorem 1", ``DatedProjection.selected_dist_le),
   ("Theorem 1", ``DatedProjection.chain_contraction),
   ("Theorem 1", ``DatedProjection.endpoint_le_chain),
   ("Theorem 3", ``DatedProjection.scalar_projection_pythagoras),
   ("Theorem 3", ``DatedProjection.positive_quadratic_diagonal),
   ("Theorem 3", ``DatedProjection.integrated_diagonal_order),
   ("Theorem 3", ``DatedProjection.matrixSq_nonnegative),
   ("Theorem 3", ``DatedProjection.matrix_diagonal_sq),
   ("Theorem 3", ``DatedProjection.diagonal_sub),
   ("Theorem 3", ``DatedProjection.matrix_projection_pythagoras),
   ("Theorem 3", ``DatedProjection.matrix_eq_of_sq_sub_zero),
   ("Theorem 3", ``DatedProjection.spectral_projection_certificate),
   ("Theorem 3", ``DatedProjection.spectral_unique_nearest),
   ("Lemma 4", ``DatedProjection.bounded_linear_coefficient),
   ("Lemma 4", ``DatedProjection.ray_identity_concavity),
   ("Theorem 5 / Corollary 6", ``DatedProjection.concave_coordinate_feasibility),
   ("Theorem 5 / Corollary 6", ``DatedProjection.product_geodesic_sq),
   ("Theorem 5 / Corollary 6", ``DatedProjection.product_distance_zero_dates),
   ("Theorem 5 / Corollary 6", ``DatedProjection.retraction_distance_to_fixed),
   ("Theorem 5 / Corollary 6", ``DatedProjection.retraction_objective),
   ("Theorem 7", ``DatedProjection.split_residual),
   ("Theorem 7", ``DatedProjection.span_nonnegative),
   ("Theorem 7", ``DatedProjection.charge_bound),
   ("Theorem 7", ``DatedProjection.level_nested),
   ("Theorem 7", ``DatedProjection.ramp_integral),
   ("Theorem 7", ``DatedProjection.hinge_integral),
   ("Theorem 7", ``DatedProjection.hinge_cut),
   ("Theorem 7", ``DatedProjection.loss_integral),
   ("Theorem 7", ``DatedProjection.schedule_optimal),
   ("Theorem 7", ``DatedProjection.cut_schedule),
   ("Theorem 7", ``DatedProjection.joint_minimum)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/PaperName/comparator.json`), as the Solution restates them. -/
def solutionResults : List Name :=
  [``DatedProjectionChallenge.dated_diagonal,
   ``DatedProjectionChallenge.dated_off_diagonal,
   ``DatedProjectionChallenge.dated_feasible,
   ``DatedProjectionChallenge.dated_extensive,
   ``DatedProjectionChallenge.dated_isTimeTree,
   ``DatedProjectionChallenge.dated_fixed_iff,
   ``DatedProjectionChallenge.dated_idempotent,
   ``DatedProjectionChallenge.dated_composition,
   ``DatedProjectionChallenge.dated_commute,
   ``DatedProjectionChallenge.dated_cutoff,
   ``DatedProjectionChallenge.dated_monotone,
   ``DatedProjectionChallenge.selection_sq_le,
   ``DatedProjectionChallenge.selected_dist_le,
   ``DatedProjectionChallenge.chain_contraction,
   ``DatedProjectionChallenge.endpoint_le_chain,
   ``DatedProjectionChallenge.scalar_projection_pythagoras,
   ``DatedProjectionChallenge.positive_quadratic_diagonal,
   ``DatedProjectionChallenge.integrated_diagonal_order,
   ``DatedProjectionChallenge.matrixSq_nonnegative,
   ``DatedProjectionChallenge.matrix_diagonal_sq,
   ``DatedProjectionChallenge.diagonal_sub,
   ``DatedProjectionChallenge.matrix_projection_pythagoras,
   ``DatedProjectionChallenge.matrix_eq_of_sq_sub_zero,
   ``DatedProjectionChallenge.spectral_projection_certificate,
   ``DatedProjectionChallenge.spectral_unique_nearest,
   ``DatedProjectionChallenge.bounded_linear_coefficient,
   ``DatedProjectionChallenge.ray_identity_concavity,
   ``DatedProjectionChallenge.concave_coordinate_feasibility,
   ``DatedProjectionChallenge.product_geodesic_sq,
   ``DatedProjectionChallenge.product_distance_zero_dates,
   ``DatedProjectionChallenge.retraction_distance_to_fixed,
   ``DatedProjectionChallenge.retraction_objective,
   ``DatedProjectionChallenge.split_residual,
   ``DatedProjectionChallenge.span_nonnegative,
   ``DatedProjectionChallenge.charge_bound,
   ``DatedProjectionChallenge.level_nested,
   ``DatedProjectionChallenge.ramp_integral,
   ``DatedProjectionChallenge.hinge_integral,
   ``DatedProjectionChallenge.hinge_cut,
   ``DatedProjectionChallenge.loss_integral,
   ``DatedProjectionChallenge.schedule_optimal,
   ``DatedProjectionChallenge.cut_schedule,
   ``DatedProjectionChallenge.joint_minimum]

/-- Lean's standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isLibraryModule (m : Name) : Bool :=
  (`DatedProjection).isPrefixOf m && m != `DatedProjection.Challenge

/-- The constants declared in the library. -/
def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
def usedConstants (env : Environment) (c : Name) : Array Name :=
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
def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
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
def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
def resultUses (env : Environment) (library results : NameSet) (root : Name) :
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
def docLabels (env : Environment) (c : Name) : IO (Array String) := do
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
    let usesStr := if uses.isEmpty then "None" else ", ".intercalate (uses.map fun u => s!"`{u}`")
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
