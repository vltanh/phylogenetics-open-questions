module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all PendantInfluence.Defs
import all PendantInfluence.Main
import all PendantInfluence.Solution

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

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

To adapt: generate the `import all` lines, fill in the three lists, and set `isLibraryModule`:
with one paper, every module under the root `PendantInfluence` but the Challenge; with several, the root
`ProjectName` and each paper's Solution module.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("eq:merge", ``PendantInfluence.literal_profile),
   ("eq:accuracy", ``PendantInfluence.accuracy_profile),
   ("thm:classification", ``PendantInfluence.root_adjacent_change),
   ("thm:classification", ``PendantInfluence.root_adjacent_strict),
   ("thm:effect", ``PendantInfluence.exact_influence),
   ("thm:effect", ``PendantInfluence.sign_certificate),
   ("lem:witnesses", ``PendantInfluence.negative_shape),
   ("lem:witnesses", ``PendantInfluence.negative_exact),
   ("lem:witnesses", ``PendantInfluence.positive_exact),
   ("lem:witnesses", ``PendantInfluence.negative_single_tip),
   ("thm:classification", ``PendantInfluence.strict_interior_negative),
   ("thm:classification", ``PendantInfluence.strict_interior_positive),
   ("cor:algorithm", ``PendantInfluence.linear_pass_bound),
   ("thm:classification", ``PendantInfluence.root_adjacent_bounds),
   ("cor:algorithm", ``PendantInfluence.cached_scan_correct),
   ("cor:algorithm", ``PendantInfluence.cached_scan_coverage),
   ("cor:algorithm", ``PendantInfluence.cached_scan_size),
   ("cor:algorithm", ``PendantInfluence.cached_linear_work),
   ("lem:chain", ``PendantInfluence.clone_profile),
   ("lem:chain", ``PendantInfluence.uniform_chain_difference)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/PendantInfluence/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``PendantInfluenceChallenge.literal_profile,
   ``PendantInfluenceChallenge.accuracy_profile,
   ``PendantInfluenceChallenge.root_adjacent_change,
   ``PendantInfluenceChallenge.root_adjacent_strict,
   ``PendantInfluenceChallenge.exact_influence,
   ``PendantInfluenceChallenge.sign_certificate,
   ``PendantInfluenceChallenge.negative_shape,
   ``PendantInfluenceChallenge.negative_exact,
   ``PendantInfluenceChallenge.positive_exact,
   ``PendantInfluenceChallenge.negative_single_tip,
   ``PendantInfluenceChallenge.strict_interior_negative,
   ``PendantInfluenceChallenge.strict_interior_positive,
   ``PendantInfluenceChallenge.linear_pass_bound,
   ``PendantInfluenceChallenge.root_adjacent_bounds,
   ``PendantInfluenceChallenge.cached_scan_correct,
   ``PendantInfluenceChallenge.cached_scan_coverage,
   ``PendantInfluenceChallenge.cached_scan_size,
   ``PendantInfluenceChallenge.cached_linear_work]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `PendantInfluence` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`PendantInfluence).isPrefixOf m && m != `PendantInfluence.Challenge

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
-- This package's explicit statement map supplies labels for the unchanged original
-- theorem docstrings. Dependency traversal still uses actual compiled proof terms.
meta def docLabels (_env : Environment) (c : Name) : IO (Array String) := do
  return (paperResults.filterMap fun (label, n) => if n == c then some label else none).toArray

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
