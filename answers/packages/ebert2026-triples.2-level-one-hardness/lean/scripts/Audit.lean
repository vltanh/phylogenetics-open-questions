module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all LevelOneTriples.Anchor
import all LevelOneTriples.Cone
import all LevelOneTriples.Defs
import all LevelOneTriples.Encoding
import all LevelOneTriples.Fan
import all LevelOneTriples.KColor
import all LevelOneTriples.KDefs
import all LevelOneTriples.KLevelDefs
import all LevelOneTriples.KLocked
import all LevelOneTriples.KMain
import all LevelOneTriples.KPack
import all LevelOneTriples.KPeak
import all LevelOneTriples.KReductions
import all LevelOneTriples.KSupports
import all LevelOneTriples.KWAbove
import all LevelOneTriples.KWDegree
import all LevelOneTriples.KWDisplay
import all LevelOneTriples.KWGraph
import all LevelOneTriples.KWJoin
import all LevelOneTriples.KWPairs
import all LevelOneTriples.KWPaths
import all LevelOneTriples.KWRoot
import all LevelOneTriples.KWTriples
import all LevelOneTriples.KWitness
import all LevelOneTriples.Links
import all LevelOneTriples.Main
import all LevelOneTriples.Order
import all LevelOneTriples.Reductions
import all LevelOneTriples.SplitDefs
import all LevelOneTriples.Tree
import all LevelOneTriples.Unicycle
import all LevelOneTriples.WAbove
import all LevelOneTriples.WAnchors
import all LevelOneTriples.WDegree
import all LevelOneTriples.WGraph
import all LevelOneTriples.WLabels
import all LevelOneTriples.WPaths
import all LevelOneTriples.WRoot
import all LevelOneTriples.WTriples
import all LevelOneTriples.Witness
import all LevelOneTriples.WitnessDefs
import all LevelOneTriples.Solution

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
  [("level_one_reduction_correct", ``LevelOneTriples.level_one_reduction_correct),
   ("normal_one_reticulation_reduction_correct", ``LevelOneTriples.normal_one_reticulation_reduction_correct),
   ("bounded_tree_reduction_correct", ``LevelOneTriples.bounded_tree_reduction_correct),
   ("encode_equivalence", ``LevelOneTriples.encode_equivalence),
   ("ordered_forbiddens", ``LevelOneTriples.ordered_forbiddens),
   ("decode_forbiddens", ``LevelOneTriples.decode_forbiddens),
   ("cactus_lca", ``LevelOneTriples.cactus_lca),
   ("one_reticulation_level_one", ``LevelOneTriples.one_reticulation_level_one),
   ("anchor_color", ``LevelOneTriples.anchor_color),
   ("network_witness", ``LevelOneTriples.network_witness),
   ("cactus_reverse", ``LevelOneTriples.cactus_reverse),
   ("reduced_cactus_correct", ``LevelOneTriples.reduced_cactus_correct),
   ("reduced_normal_correct", ``LevelOneTriples.reduced_normal_correct),
   ("tree_color", ``LevelOneTriples.tree_color),
   ("tree_witness", ``LevelOneTriples.tree_witness),
   ("global_level", ``LevelOneTriples.global_level),
   ("forcing_lower", ``LevelOneTriples.forcing_lower),
   ("k_color", ``LevelOneTriples.k_color),
   ("k_witness", ``LevelOneTriples.k_witness),
   ("fixed_level_reverse", ``LevelOneTriples.fixed_level_reverse),
   ("fixed_level_normal", ``LevelOneTriples.fixed_level_normal),
   ("fixed_level_correct", ``LevelOneTriples.fixed_level_correct)]

meta def solutionResults : List Name :=
  [``LevelOneTriplesChallenge.level_one_reduction_correct,
   ``LevelOneTriplesChallenge.normal_one_reticulation_reduction_correct,
   ``LevelOneTriplesChallenge.bounded_tree_reduction_correct,
   ``LevelOneTriplesChallenge.encode_equivalence,
   ``LevelOneTriplesChallenge.ordered_forbiddens,
   ``LevelOneTriplesChallenge.decode_forbiddens,
   ``LevelOneTriplesChallenge.cactus_lca,
   ``LevelOneTriplesChallenge.one_reticulation_level_one,
   ``LevelOneTriplesChallenge.anchor_color,
   ``LevelOneTriplesChallenge.network_witness,
   ``LevelOneTriplesChallenge.cactus_reverse,
   ``LevelOneTriplesChallenge.reduced_cactus_correct,
   ``LevelOneTriplesChallenge.reduced_normal_correct,
   ``LevelOneTriplesChallenge.tree_color,
   ``LevelOneTriplesChallenge.tree_witness,
   ``LevelOneTriplesChallenge.global_level,
   ``LevelOneTriplesChallenge.forcing_lower,
   ``LevelOneTriplesChallenge.k_color,
   ``LevelOneTriplesChallenge.k_witness,
   ``LevelOneTriplesChallenge.fixed_level_reverse,
   ``LevelOneTriplesChallenge.fixed_level_normal,
   ``LevelOneTriplesChallenge.fixed_level_correct]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`LevelOneTriples).isPrefixOf m && m != `LevelOneTriples.Challenge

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
