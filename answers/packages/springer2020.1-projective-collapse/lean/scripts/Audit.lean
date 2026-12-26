module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `PaperName/`
-- (`Basic/`, `External/` and the paper's library) and the paper's Solution in `palomar/`, but no
-- Challenge, which holds a copy of the paper's definitions under the library's names. Generate the
-- lines with
--   { find PaperName -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- With several papers (references/multi-paper.md), `find ProjectName` in place of `find PaperName`
-- lists every paper's modules and `Common/`, and the second `find` every paper's Solution.

import all ProjectiveCollapse.Defs
import all ProjectiveCollapse.Main
import all ProjectiveCollapse.Bounds
import all ProjectiveCollapse.Carriers
import all ProjectiveCollapse.Solution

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
  [("history_topology", ``ProjectiveCollapse.history_topology),
   ("abc_topology", ``ProjectiveCollapse.abc_topology),
   ("early_ab_topology", ``ProjectiveCollapse.early_ab_topology),
   ("early_cd_topology", ``ProjectiveCollapse.early_cd_topology),
   ("root_score_equal", ``ProjectiveCollapse.root_score_equal),
   ("abc_average_equal", ``ProjectiveCollapse.abc_average_equal),
   ("background_equal", ``ProjectiveCollapse.background_equal),
   ("caterpillar_decomposition", ``ProjectiveCollapse.caterpillar_decomposition),
   ("balanced_decomposition", ``ProjectiveCollapse.balanced_decomposition),
   ("caterpillar_dominance", ``ProjectiveCollapse.caterpillar_dominance),
   ("balanced_dominance", ``ProjectiveCollapse.balanced_dominance),
   ("exp_interval_positive", ``ProjectiveCollapse.exp_interval_positive),
   ("survival_positive", ``ProjectiveCollapse.survival_positive),
   ("root_witness_positive", ``ProjectiveCollapse.root_witness_positive),
   ("root_continuation_lower", ``ProjectiveCollapse.root_continuation_lower),
   ("initial_root_lower", ``ProjectiveCollapse.initial_root_lower),
   ("balanced_early_positive", ``ProjectiveCollapse.balanced_early_positive),
   ("caterpillar_early_positive", ``ProjectiveCollapse.caterpillar_early_positive),
   ("threshold_tail_positive", ``ProjectiveCollapse.threshold_tail_positive),
   ("poisson_tail_positive", ``ProjectiveCollapse.poisson_tail_positive),
   ("balanced_strict", ``ProjectiveCollapse.balanced_strict),
   ("caterpillar_strict", ``ProjectiveCollapse.caterpillar_strict),
   ("path_exponential", ``ProjectiveCollapse.path_exponential),
   ("collapse_probability_bounds", ``ProjectiveCollapse.collapse_probability_bounds),
   ("poisson_path_retention", ``ProjectiveCollapse.poisson_path_retention),
   ("subdivision_iff", ``ProjectiveCollapse.subdivision_iff),
   ("threshold_not_subdivision", ``ProjectiveCollapse.threshold_not_subdivision),
   ("profile_maximum", ``ProjectiveCollapse.profile_maximum),
   ("exp_set_integral_bound", ``ProjectiveCollapse.exp_set_integral_bound),
   ("avg_bound", ``ProjectiveCollapse.avg_bound),
   ("initial_bound", ``ProjectiveCollapse.initial_bound),
   ("survival_le_one", ``ProjectiveCollapse.survival_le_one),
   ("root_choice_bound", ``ProjectiveCollapse.root_choice_bound),
   ("root_continuation_bound", ``ProjectiveCollapse.root_continuation_bound),
   ("root_score_bound", ``ProjectiveCollapse.root_score_bound),
   ("after_first_bound", ``ProjectiveCollapse.after_first_bound),
   ("background_bound", ``ProjectiveCollapse.background_bound),
   ("balanced_wrong_finite", ``ProjectiveCollapse.balanced_wrong_finite),
   ("caterpillar_wrong_finite", ``ProjectiveCollapse.caterpillar_wrong_finite),
   ("threshold_bounded", ``ProjectiveCollapse.threshold_bounded),
   ("poisson_bounded", ``ProjectiveCollapse.poisson_bounded),
   ("strict_quartet_signal", ``ProjectiveCollapse.strict_quartet_signal),
   ("threshold_signal", ``ProjectiveCollapse.threshold_signal),
   ("poisson_signal", ``ProjectiveCollapse.poisson_signal),
   ("carrier_count_rename", ``ProjectiveCollapse.carrier_count_rename),
   ("carrier_set_rename", ``ProjectiveCollapse.carrier_set_rename),
   ("carrier_cluster_rename", ``ProjectiveCollapse.carrier_cluster_rename),
   ("carrier_displays_rename", ``ProjectiveCollapse.carrier_displays_rename),
   ("carrier_inner_rename", ``ProjectiveCollapse.carrier_inner_rename),
   ("carrier_path_rename", ``ProjectiveCollapse.carrier_path_rename),
   ("carrier_swap_bc", ``ProjectiveCollapse.carrier_swap_bc),
   ("carrier_swap_ac", ``ProjectiveCollapse.carrier_swap_ac),
   ("carrier_singleton_no_inner", ``ProjectiveCollapse.carrier_singleton_no_inner),
   ("carrier_count_inflate", ``ProjectiveCollapse.carrier_count_inflate),
   ("carrier_inner_inflate", ``ProjectiveCollapse.carrier_inner_inflate),
   ("carrier_path_inflate", ``ProjectiveCollapse.carrier_path_inflate),
   ("carrier_count_change_outer", ``ProjectiveCollapse.carrier_count_change_outer),
   ("carrier_inner_change_outer", ``ProjectiveCollapse.carrier_inner_change_outer),
   ("carrier_path_change_outer", ``ProjectiveCollapse.carrier_path_change_outer),
   ("full_threshold_carrier_invariant", ``ProjectiveCollapse.full_threshold_carrier_invariant),
   ("full_threshold_of_long_edge", ``ProjectiveCollapse.full_threshold_of_long_edge)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/PaperName/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``ProjectiveCollapseChallenge.history_topology,
   ``ProjectiveCollapseChallenge.abc_topology,
   ``ProjectiveCollapseChallenge.early_ab_topology,
   ``ProjectiveCollapseChallenge.early_cd_topology,
   ``ProjectiveCollapseChallenge.root_score_equal,
   ``ProjectiveCollapseChallenge.abc_average_equal,
   ``ProjectiveCollapseChallenge.background_equal,
   ``ProjectiveCollapseChallenge.caterpillar_decomposition,
   ``ProjectiveCollapseChallenge.balanced_decomposition,
   ``ProjectiveCollapseChallenge.caterpillar_dominance,
   ``ProjectiveCollapseChallenge.balanced_dominance,
   ``ProjectiveCollapseChallenge.exp_interval_positive,
   ``ProjectiveCollapseChallenge.survival_positive,
   ``ProjectiveCollapseChallenge.root_witness_positive,
   ``ProjectiveCollapseChallenge.root_continuation_lower,
   ``ProjectiveCollapseChallenge.initial_root_lower,
   ``ProjectiveCollapseChallenge.balanced_early_positive,
   ``ProjectiveCollapseChallenge.caterpillar_early_positive,
   ``ProjectiveCollapseChallenge.threshold_tail_positive,
   ``ProjectiveCollapseChallenge.poisson_tail_positive,
   ``ProjectiveCollapseChallenge.balanced_strict,
   ``ProjectiveCollapseChallenge.caterpillar_strict,
   ``ProjectiveCollapseChallenge.path_exponential,
   ``ProjectiveCollapseChallenge.collapse_probability_bounds,
   ``ProjectiveCollapseChallenge.poisson_path_retention,
   ``ProjectiveCollapseChallenge.subdivision_iff,
   ``ProjectiveCollapseChallenge.threshold_not_subdivision,
   ``ProjectiveCollapseChallenge.profile_maximum,
   ``ProjectiveCollapseChallenge.exp_set_integral_bound,
   ``ProjectiveCollapseChallenge.avg_bound,
   ``ProjectiveCollapseChallenge.initial_bound,
   ``ProjectiveCollapseChallenge.survival_le_one,
   ``ProjectiveCollapseChallenge.root_choice_bound,
   ``ProjectiveCollapseChallenge.root_continuation_bound,
   ``ProjectiveCollapseChallenge.root_score_bound,
   ``ProjectiveCollapseChallenge.after_first_bound,
   ``ProjectiveCollapseChallenge.background_bound,
   ``ProjectiveCollapseChallenge.balanced_wrong_finite,
   ``ProjectiveCollapseChallenge.caterpillar_wrong_finite,
   ``ProjectiveCollapseChallenge.threshold_bounded,
   ``ProjectiveCollapseChallenge.poisson_bounded,
   ``ProjectiveCollapseChallenge.strict_quartet_signal,
   ``ProjectiveCollapseChallenge.threshold_signal,
   ``ProjectiveCollapseChallenge.poisson_signal,
   ``ProjectiveCollapseChallenge.carrier_count_rename,
   ``ProjectiveCollapseChallenge.carrier_set_rename,
   ``ProjectiveCollapseChallenge.carrier_cluster_rename,
   ``ProjectiveCollapseChallenge.carrier_displays_rename,
   ``ProjectiveCollapseChallenge.carrier_inner_rename,
   ``ProjectiveCollapseChallenge.carrier_path_rename,
   ``ProjectiveCollapseChallenge.carrier_swap_bc,
   ``ProjectiveCollapseChallenge.carrier_swap_ac,
   ``ProjectiveCollapseChallenge.carrier_singleton_no_inner,
   ``ProjectiveCollapseChallenge.carrier_count_inflate,
   ``ProjectiveCollapseChallenge.carrier_inner_inflate,
   ``ProjectiveCollapseChallenge.carrier_path_inflate,
   ``ProjectiveCollapseChallenge.carrier_count_change_outer,
   ``ProjectiveCollapseChallenge.carrier_inner_change_outer,
   ``ProjectiveCollapseChallenge.carrier_path_change_outer,
   ``ProjectiveCollapseChallenge.full_threshold_carrier_invariant,
   ``ProjectiveCollapseChallenge.full_threshold_of_long_edge]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `PaperName` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`ProjectiveCollapse).isPrefixOf m && m != `ProjectiveCollapse.Challenge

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
