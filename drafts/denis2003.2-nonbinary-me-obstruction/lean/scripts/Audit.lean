import Lean.Elab.Command
import Lean.DocString
import NonbinaryME.Binary
import NonbinaryME.BinaryDefs
import NonbinaryME.Constrained
import NonbinaryME.ConstrainedDefs
import NonbinaryME.Defs
import NonbinaryME.Grafting
import NonbinaryME.LeastSquares
import NonbinaryME.Main
import NonbinaryME.Quartet
import NonbinaryME.Threshold
import NonbinaryME.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

These legacy, non-module library files export their proofs through ordinary imports. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

The lists below cover all numbered results and compared statements. `isLibraryModule` selects
every module under `NonbinaryME` except the Challenge.
All ten proof and definition modules and the Solution are explicitly imported. The Challenge
is excluded because its specification holes are deliberate.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
def paperResults : List (String × Name) :=
  [("Lemma 1: actual unique star minimizer", ``NonbinaryME.fitStar_spec),
   ("Lemma 1: star total score", ``NonbinaryME.fitStar_total),
   ("Lemma 1: actual unique binary minimizer", ``NonbinaryME.fitBinary_spec),
   ("Lemma 1: binary total score", ``NonbinaryME.fitBinary_total),
   ("Theorem 2: all quartet candidates", ``NonbinaryME.full_quartet_classification),
   ("Theorem 2: safe-star criterion", ``NonbinaryME.star_safe_iff),
   ("Theorem 3: ordered weights", ``NonbinaryME.ordered_star_safe_iff),
   ("Theorem 3: universal safe range", ``NonbinaryME.weight_range_safe),
   ("Theorem 3: sharpness of the range", ``NonbinaryME.family_range_sharp),
   ("Theorem 4: positive family", ``NonbinaryME.positive_family),
   ("Theorem 4: vanishing internal-edge multiplier", ``NonbinaryME.arbitrarily_small_multiplier),
   ("Theorem 4: rational positive witness", ``NonbinaryME.rational_witness),
   ("Theorem 5: four-block extension", ``NonbinaryME.positive_grafted_obstruction),
   ("Theorem 6: exact score contrast", ``NonbinaryME.witness_score_identity),
   ("Theorem 6: open robustness radius", ``NonbinaryME.witness_score_robust),
   ("Theorem 6: sharp boundary", ``NonbinaryME.witness_score_boundary),
   ("Theorem 7: constrained loss certificate", ``NonbinaryME.constrained_loss_gap),
   ("Theorem 7: wrong binary NNLS fits", ``NonbinaryME.nonnegative_binary_witness)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/PaperName/comparator.json`), as the Solution restates them. -/
def solutionResults : List Name :=
  [``NonbinaryMEChallenge.fitStar_spec,
   ``NonbinaryMEChallenge.fitStar_total,
   ``NonbinaryMEChallenge.fitBinary_spec,
   ``NonbinaryMEChallenge.fitBinary_total,
   ``NonbinaryMEChallenge.full_quartet_classification,
   ``NonbinaryMEChallenge.star_safe_iff,
   ``NonbinaryMEChallenge.ordered_star_safe_iff,
   ``NonbinaryMEChallenge.weight_range_safe,
   ``NonbinaryMEChallenge.family_range_sharp,
   ``NonbinaryMEChallenge.positive_family,
   ``NonbinaryMEChallenge.arbitrarily_small_multiplier,
   ``NonbinaryMEChallenge.rational_witness,
   ``NonbinaryMEChallenge.positive_grafted_obstruction,
   ``NonbinaryMEChallenge.witness_score_identity,
   ``NonbinaryMEChallenge.witness_score_robust,
   ``NonbinaryMEChallenge.witness_score_boundary,
   ``NonbinaryMEChallenge.constrained_loss_gap,
   ``NonbinaryMEChallenge.nonnegative_binary_witness]

/-- Lean's standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `PaperName` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
def isLibraryModule (m : Name) : Bool :=
  (`NonbinaryME).isPrefixOf m && m != `NonbinaryME.Challenge

/-- The constants declared in the library. -/
def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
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
