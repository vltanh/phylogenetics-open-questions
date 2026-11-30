module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all TropicalKernels.Cube
import all TropicalKernels.Defs
import all TropicalKernels.Features
import all TropicalKernels.Geometry
import all TropicalKernels.Nugget
import all TropicalKernels.Radial
import all TropicalKernels.Witnesses
import all TropicalKernels.Solution

/-! Future compiled axiom/dependency audit adapted from the reference layout. Not run. -/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Theorem 1: finite-metric caterpillar realization and common diameter", ``TropicalKernels.finite_metric_caterpillar_embedding),
   ("Theorem 1: finite-metric caterpillar realization and common diameter", ``TropicalKernels.normalize_strict_heights),
   ("Theorem 1: finite-metric caterpillar realization and common diameter", ``TropicalKernels.normalization_preserves_distance),
   ("Lemma 2: exact two-group certificate and bound (5)", ``TropicalKernels.bipartite_metric),
   ("Lemma 2: exact two-group certificate and bound (5)", ``TropicalKernels.bipartite_weight_zero),
   ("Lemma 2: exact two-group certificate and bound (5)", ``TropicalKernels.bipartite_radial_quadratic),
   ("Lemma 2: exact two-group certificate and bound (5)", ``TropicalKernels.radial_drop_threshold),
   ("Theorem 3: universal radial profiles are exactly constant plus nugget", ``TropicalKernels.two_scale_metric),
   ("Theorem 3: universal radial profiles are exactly constant plus nugget", ``TropicalKernels.two_scale_radial_quadratic),
   ("Theorem 3: universal radial profiles are exactly constant plus nugget", ``TropicalKernels.equality_kernel_gram),
   ("Theorem 3: universal radial profiles are exactly constant plus nugget", ``TropicalKernels.metric_universal_nugget_iff),
   ("Theorem 3: universal radial profiles are exactly constant plus nugget", ``TropicalKernels.caterpillar_universal_nugget_iff),
   ("Theorem 3: continuity at zero forces a constant profile", ``TropicalKernels.universal_radial_constant),
   ("Theorem 4: finite supremum-norm configurations inside each fixed n≥7 caterpillar space", ``TropicalKernels.cube_certificate),
   ("Theorem 4: finite supremum-norm configurations inside each fixed n≥7 caterpillar space", ``TropicalKernels.finite_cube_caterpillar_embedding),
   ("Corollary 5: every positive exponent has a finite obstruction, including bound (6)", ``TropicalKernels.no_universal_exponential),
   ("Corollary 5: every positive exponent has a finite obstruction, including bound (6)", ``TropicalKernels.all_power_negative_type_failure),
   ("Corollary 5: every positive exponent has a finite obstruction, including bound (6)", ``TropicalKernels.power_negative_type_threshold),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_certificate),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_distance),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_weight_zero),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_negative_type_quadratic),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_kernel_polynomial),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_kernel_negative),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_laplace_every_bandwidth),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_ultrametric),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_laws_probability),
   ("Proposition 6 and equation (9): eight-tree four-taxon Laplace and energy obstruction", ``TropicalKernels.witness_negative_energy),
   ("Proposition 7: positive binary equal-diameter witnesses at every n≥4", ``TropicalKernels.binary_certificate),
   ("Proposition 7: positive binary equal-diameter witnesses at every n≥4", ``TropicalKernels.binary_distance),
   ("Proposition 7: positive binary equal-diameter witnesses at every n≥4", ``TropicalKernels.binary_witness_strict),
   ("Proposition 7: positive binary equal-diameter witnesses at every n≥4", ``TropicalKernels.binary_negative_type_quadratic),
   ("Proposition 7: positive binary equal-diameter witnesses at every n≥4", ``TropicalKernels.binary_negative_energy),
   ("Proposition 7: positive binary equal-diameter witnesses at every n≥4", ``TropicalKernels.extended_binary_distance),
   ("Proposition 7: positive binary equal-diameter witnesses at every n≥4", ``TropicalKernels.extended_binary_strict),
   ("Proposition 7: positive binary equal-diameter witnesses at every n≥4", ``TropicalKernels.all_taxa_binary_not_CND),
   ("Proposition 8: three-taxon squared-distance tripod obstruction", ``TropicalKernels.tripod_certificate),
   ("Proposition 8: three-taxon squared-distance tripod obstruction", ``TropicalKernels.tripod_square_failure),
   ("Proposition 8: three-taxon squared-distance tripod obstruction", ``TropicalKernels.tripod_positive_ultrametric),
   ("Proposition 9: projective invariance, injectivity and permutation equivariance of centering", ``TropicalKernels.centered_shift),
   ("Proposition 9: projective invariance, injectivity and permutation equivariance of centering", ``TropicalKernels.centered_projective_injective),
   ("Proposition 9: projective invariance, injectivity and permutation equivariance of centering", ``TropicalKernels.centered_permutation)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/PaperName/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``TropicalKernelsChallenge.finite_metric_caterpillar_embedding,
   ``TropicalKernelsChallenge.normalize_strict_heights,
   ``TropicalKernelsChallenge.normalization_preserves_distance,
   ``TropicalKernelsChallenge.bipartite_metric,
   ``TropicalKernelsChallenge.bipartite_weight_zero,
   ``TropicalKernelsChallenge.bipartite_radial_quadratic,
   ``TropicalKernelsChallenge.radial_drop_threshold,
   ``TropicalKernelsChallenge.two_scale_metric,
   ``TropicalKernelsChallenge.two_scale_radial_quadratic,
   ``TropicalKernelsChallenge.equality_kernel_gram,
   ``TropicalKernelsChallenge.metric_universal_nugget_iff,
   ``TropicalKernelsChallenge.caterpillar_universal_nugget_iff,
   ``TropicalKernelsChallenge.universal_radial_constant,
   ``TropicalKernelsChallenge.cube_certificate,
   ``TropicalKernelsChallenge.finite_cube_caterpillar_embedding,
   ``TropicalKernelsChallenge.no_universal_exponential,
   ``TropicalKernelsChallenge.all_power_negative_type_failure,
   ``TropicalKernelsChallenge.power_negative_type_threshold,
   ``TropicalKernelsChallenge.witness_certificate,
   ``TropicalKernelsChallenge.witness_distance,
   ``TropicalKernelsChallenge.witness_weight_zero,
   ``TropicalKernelsChallenge.witness_negative_type_quadratic,
   ``TropicalKernelsChallenge.witness_kernel_polynomial,
   ``TropicalKernelsChallenge.witness_kernel_negative,
   ``TropicalKernelsChallenge.witness_laplace_every_bandwidth,
   ``TropicalKernelsChallenge.witness_ultrametric,
   ``TropicalKernelsChallenge.witness_laws_probability,
   ``TropicalKernelsChallenge.witness_negative_energy,
   ``TropicalKernelsChallenge.binary_certificate,
   ``TropicalKernelsChallenge.binary_distance,
   ``TropicalKernelsChallenge.binary_witness_strict,
   ``TropicalKernelsChallenge.binary_negative_type_quadratic,
   ``TropicalKernelsChallenge.binary_negative_energy,
   ``TropicalKernelsChallenge.extended_binary_distance,
   ``TropicalKernelsChallenge.extended_binary_strict,
   ``TropicalKernelsChallenge.all_taxa_binary_not_CND,
   ``TropicalKernelsChallenge.tripod_certificate,
   ``TropicalKernelsChallenge.tripod_square_failure,
   ``TropicalKernelsChallenge.tripod_positive_ultrametric,
   ``TropicalKernelsChallenge.centered_shift,
   ``TropicalKernelsChallenge.centered_projective_injective,
   ``TropicalKernelsChallenge.centered_permutation]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `PaperName` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`TropicalKernels).isPrefixOf m && m != `TropicalKernels.Challenge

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
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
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
