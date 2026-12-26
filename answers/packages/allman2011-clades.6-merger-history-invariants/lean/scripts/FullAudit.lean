-- Legacy non-module sources expose all proof bodies through ordinary imports.

import Lean.Elab.Command
import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `PaperName/`
-- (`Basic/`, `External/` and the paper's library) and the paper's Solution in `palomar/`, but no
-- Challenge, which holds a copy of the paper's definitions under the library's names. Generate the
-- lines with
--   { find PaperName -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- With several papers (references/multi-paper.md), `find ProjectName` in place of `find PaperName`
-- lists every paper's modules and `Common/`, and the second `find` every paper's Solution.

import CladeHistories.Defs
import CladeHistories.Small
import CladeHistories.Kernel
import CladeHistories.Fan
import CladeHistories.Main
import CladeHistories.Solution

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

These legacy non-module libraries expose their theorem proofs through ordinary imports. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

To adapt: generate the `import all` lines, fill in the three lists, and set `isLibraryModule`:
with one paper, every module under the root `PaperName` but the Challenge; with several, the root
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
  [("Target 1", ``CladeHistories.balanced4_extra),
   ("Target 2", ``CladeHistories.caterpillar4_extra),
   ("Target 3", ``CladeHistories.balanced5_extra_one),
   ("Target 4", ``CladeHistories.balanced5_extra_two),
   ("Target 5", ``CladeHistories.pseudocaterpillar5_extra),
   ("Target 6", ``CladeHistories.caterpillar5_extra),
   ("Target 7", ``CladeHistories.all_extra_means),
   ("Target 8", ``CladeHistories.arbitrary_history_mixture),
   ("Target 9", ``CladeHistories.score_frequency_bridge),
   ("Target 10", ``CladeHistories.rate_strictMono),
   ("Target 11", ``CladeHistories.rate_choose),
   ("Target 12", ``CladeHistories.countCoefficient_diagonal_ne_zero),
   ("Target 13", ``CladeHistories.countPolynomial_coefficient),
   ("Target 14", ``CladeHistories.count_polynomials_independent),
   ("Target 15", ``CladeHistories.count_kernel_separates),
   ("Target 16", ``CladeHistories.count_kernel_separates_open),
   ("Target 17", ``CladeHistories.protocol_zero_iff),
   ("Target 18", ``CladeHistories.protocol_open_zero_iff),
   ("Target 19", ``CladeHistories.pair_root_probability),
   ("Target 20", ``CladeHistories.triple_root_probability),
   ("Target 21", ``CladeHistories.stem_conditioning_table),
   ("Target 22", ``CladeHistories.entrance_conditioning_table),
   ("Target 23", ``CladeHistories.fan_conditioning_bridge),
   ("Target 24", ``CladeHistories.fan_closed_form),
   ("Target 25", ``CladeHistories.fan_linear_invariant),
   ("Target 26", ``CladeHistories.fan_asymmetry_recovery),
   ("Target 27", ``CladeHistories.fan_survival_recovery),
   ("Target 28", ``CladeHistories.fan_identifies_parameters),
   ("Target 29", ``CladeHistories.fan_all_linear_relations),
   ("Target 30", ``CladeHistories.balanced_four_fan)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/PaperName/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``CladeHistoriesChallenge.balanced4_extra,
   ``CladeHistoriesChallenge.caterpillar4_extra,
   ``CladeHistoriesChallenge.balanced5_extra_one,
   ``CladeHistoriesChallenge.balanced5_extra_two,
   ``CladeHistoriesChallenge.pseudocaterpillar5_extra,
   ``CladeHistoriesChallenge.caterpillar5_extra,
   ``CladeHistoriesChallenge.all_extra_means,
   ``CladeHistoriesChallenge.arbitrary_history_mixture,
   ``CladeHistoriesChallenge.score_frequency_bridge,
   ``CladeHistoriesChallenge.rate_strictMono,
   ``CladeHistoriesChallenge.rate_choose,
   ``CladeHistoriesChallenge.countCoefficient_diagonal_ne_zero,
   ``CladeHistoriesChallenge.countPolynomial_coefficient,
   ``CladeHistoriesChallenge.count_polynomials_independent,
   ``CladeHistoriesChallenge.count_kernel_separates,
   ``CladeHistoriesChallenge.count_kernel_separates_open,
   ``CladeHistoriesChallenge.protocol_zero_iff,
   ``CladeHistoriesChallenge.protocol_open_zero_iff,
   ``CladeHistoriesChallenge.pair_root_probability,
   ``CladeHistoriesChallenge.triple_root_probability,
   ``CladeHistoriesChallenge.stem_conditioning_table,
   ``CladeHistoriesChallenge.entrance_conditioning_table,
   ``CladeHistoriesChallenge.fan_conditioning_bridge,
   ``CladeHistoriesChallenge.fan_closed_form,
   ``CladeHistoriesChallenge.fan_linear_invariant,
   ``CladeHistoriesChallenge.fan_asymmetry_recovery,
   ``CladeHistoriesChallenge.fan_survival_recovery,
   ``CladeHistoriesChallenge.fan_identifies_parameters,
   ``CladeHistoriesChallenge.fan_all_linear_relations,
   ``CladeHistoriesChallenge.balanced_four_fan]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `PaperName` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`CladeHistories).isPrefixOf m && m != `CladeHistories.Challenge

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
