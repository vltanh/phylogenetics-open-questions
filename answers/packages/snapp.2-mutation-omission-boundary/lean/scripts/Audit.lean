module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SnappBoundary.Defs
import all SnappBoundary.Main
import all SnappBoundary.Solution
open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("triple_reconstruction", ``SnappBoundary.triple_reconstruction),
   ("triples_equal_of_pairs", ``SnappBoundary.triples_equal_of_pairs),
   ("mixture_mismatch_monotone", ``SnappBoundary.mixture_mismatch_monotone),
   ("survival_fit", ``SnappBoundary.survival_fit),
   ("path_fit", ``SnappBoundary.path_fit),
   ("equal_pairs_collapse_edge", ``SnappBoundary.equal_pairs_collapse_edge),
   ("beta_root_fit", ``SnappBoundary.beta_root_fit),
   ("quartet_normalized", ``SnappBoundary.quartet_normalized),
   ("neutral_quartet_inequality", ``SnappBoundary.neutral_quartet_inequality),
   ("obstruction_identity", ``SnappBoundary.obstruction_identity),
   ("obstruction_completed_square", ``SnappBoundary.obstruction_completed_square),
   ("sharp_threshold", ``SnappBoundary.sharp_threshold),
   ("neutral_ratio_range", ``SnappBoundary.neutral_ratio_range),
   ("neutral_ratio_inverse", ``SnappBoundary.neutral_ratio_inverse),
   ("neutral_ratio_unique", ``SnappBoundary.neutral_ratio_unique),
   ("neutral_ratio_boundary_gap", ``SnappBoundary.neutral_ratio_boundary_gap),
   ("neutral_ratio_approaches_boundary", ``SnappBoundary.neutral_ratio_approaches_boundary),
   ("neutral_ratio_separated_below", ``SnappBoundary.neutral_ratio_separated_below),
   ("fourth_moment_gap", ``SnappBoundary.fourth_moment_gap),
   ("star_mass_bounds", ``SnappBoundary.star_mass_bounds),
   ("ascertained_fit_iff", ``SnappBoundary.ascertained_fit_iff),
   ("rational_witness", ``SnappBoundary.rational_witness),
   ("ascertainment_preserves_sign", ``SnappBoundary.ascertainment_preserves_sign)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/SiteConsistency/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``SnappBoundaryChallenge.triple_reconstruction,
   ``SnappBoundaryChallenge.triples_equal_of_pairs,
   ``SnappBoundaryChallenge.mixture_mismatch_monotone,
   ``SnappBoundaryChallenge.survival_fit,
   ``SnappBoundaryChallenge.path_fit,
   ``SnappBoundaryChallenge.equal_pairs_collapse_edge,
   ``SnappBoundaryChallenge.beta_root_fit,
   ``SnappBoundaryChallenge.quartet_normalized,
   ``SnappBoundaryChallenge.neutral_quartet_inequality,
   ``SnappBoundaryChallenge.obstruction_identity,
   ``SnappBoundaryChallenge.obstruction_completed_square,
   ``SnappBoundaryChallenge.sharp_threshold,
   ``SnappBoundaryChallenge.neutral_ratio_range,
   ``SnappBoundaryChallenge.neutral_ratio_inverse,
   ``SnappBoundaryChallenge.neutral_ratio_unique,
   ``SnappBoundaryChallenge.neutral_ratio_boundary_gap,
   ``SnappBoundaryChallenge.neutral_ratio_approaches_boundary,
   ``SnappBoundaryChallenge.neutral_ratio_separated_below,
   ``SnappBoundaryChallenge.fourth_moment_gap,
   ``SnappBoundaryChallenge.star_mass_bounds,
   ``SnappBoundaryChallenge.ascertained_fit_iff,
   ``SnappBoundaryChallenge.rational_witness,
   ``SnappBoundaryChallenge.ascertainment_preserves_sign]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `SiteConsistency` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  [ `SnappBoundary.Defs, `SnappBoundary.Main, `SnappBoundary.Solution ].contains m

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
