module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Unrooted.Defs
import all Unrooted.Trees
import all Unrooted.Bounds
import all Unrooted.Sharp
import all Unrooted.Main
import all Unrooted.Solution

/-! Check the axioms used by the library and Solution. -/

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) :=
  []

meta def paperResults : List (String × Name) :=
  [("twig_leaves_pos", ``Unrooted.twig_leaves_pos),
   ("near_pos", ``Unrooted.near_pos),
   ("far_pos", ``Unrooted.far_pos),
   ("product_pos", ``Unrooted.product_pos),
   ("succ_le_two_pow", ``Unrooted.succ_le_two_pow),
   ("product_upper", ``Unrooted.product_upper),
   ("product_lower", ``Unrooted.product_lower),
   ("near_bound", ``Unrooted.near_bound),
   ("pa_step", ``Unrooted.pa_step),
   ("star_facts", ``Unrooted.star_facts),
   ("comb_facts", ``Unrooted.comb_facts),
   ("short_facts", ``Unrooted.short_facts),
   ("pow_ratio_monotone", ``Unrooted.pow_ratio_monotone),
   ("scalar_pa_ratio", ``Unrooted.scalar_pa_ratio),
   ("scalar_fp_ratio", ``Unrooted.scalar_fp_ratio),
   ("scalar_pa_gap", ``Unrooted.scalar_pa_gap),
   ("gap_sequence_bound", ``Unrooted.gap_sequence_bound),
   ("scalar_fp_gap", ``Unrooted.scalar_fp_gap),
   ("coefficient_bounds", ``Unrooted.coefficient_bounds),
   ("pa_extremizer", ``Unrooted.pa_extremizer),
   ("fp_ratio_extremizer", ``Unrooted.fp_ratio_extremizer),
   ("fp_gap_extremizer", ``Unrooted.fp_gap_extremizer),
   ("weighted_mul_bound", ``Unrooted.weighted_mul_bound),
   ("weighted_add_bound", ``Unrooted.weighted_add_bound),
   ("score_bounds", ``Unrooted.score_bounds),
   ("score_scale", ``Unrooted.score_scale),
   ("score_positive", ``Unrooted.score_positive),
   ("score_ratio_bounds", ``Unrooted.score_ratio_bounds),
   ("positive_concentration", ``Unrooted.positive_concentration),
   ("strict_gap_approach", ``Unrooted.strict_gap_approach),
   ("strict_ratio_approach", ``Unrooted.strict_ratio_approach),
   ("fan_facts", ``Unrooted.fan_facts),
   ("branch_facts", ``Unrooted.branch_facts),
   ("append_facts", ``Unrooted.append_facts),
   ("separated_coefficients", ``Unrooted.separated_coefficients),
   ("raise_score", ``Unrooted.raise_score),
   ("boost", ``Unrooted.boost),
   ("reverse_pair", ``Unrooted.reverse_pair),
   ("common_neighbour", ``Unrooted.common_neighbour),
   ("star_equal", ``Unrooted.star_equal),
   ("separated_reversal", ``Unrooted.separated_reversal)]

meta def solutionResults : List Name :=
  [``UnrootedChallenge.twig_leaves_pos,
   ``UnrootedChallenge.near_pos,
   ``UnrootedChallenge.far_pos,
   ``UnrootedChallenge.product_pos,
   ``UnrootedChallenge.succ_le_two_pow,
   ``UnrootedChallenge.product_upper,
   ``UnrootedChallenge.product_lower,
   ``UnrootedChallenge.near_bound,
   ``UnrootedChallenge.pa_step,
   ``UnrootedChallenge.star_facts,
   ``UnrootedChallenge.comb_facts,
   ``UnrootedChallenge.short_facts,
   ``UnrootedChallenge.pow_ratio_monotone,
   ``UnrootedChallenge.scalar_pa_ratio,
   ``UnrootedChallenge.scalar_fp_ratio,
   ``UnrootedChallenge.scalar_pa_gap,
   ``UnrootedChallenge.gap_sequence_bound,
   ``UnrootedChallenge.scalar_fp_gap,
   ``UnrootedChallenge.coefficient_bounds,
   ``UnrootedChallenge.pa_extremizer,
   ``UnrootedChallenge.fp_ratio_extremizer,
   ``UnrootedChallenge.fp_gap_extremizer,
   ``UnrootedChallenge.weighted_mul_bound,
   ``UnrootedChallenge.weighted_add_bound,
   ``UnrootedChallenge.score_bounds,
   ``UnrootedChallenge.score_scale,
   ``UnrootedChallenge.score_positive,
   ``UnrootedChallenge.score_ratio_bounds,
   ``UnrootedChallenge.positive_concentration,
   ``UnrootedChallenge.strict_gap_approach,
   ``UnrootedChallenge.strict_ratio_approach,
   ``UnrootedChallenge.fan_facts,
   ``UnrootedChallenge.branch_facts,
   ``UnrootedChallenge.append_facts,
   ``UnrootedChallenge.separated_coefficients,
   ``UnrootedChallenge.raise_score,
   ``UnrootedChallenge.boost,
   ``UnrootedChallenge.reverse_pair,
   ``UnrootedChallenge.common_neighbour,
   ``UnrootedChallenge.star_equal,
   ``UnrootedChallenge.separated_reversal]

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`Unrooted).isPrefixOf m && m != `Unrooted.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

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

meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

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
  -- Record dependencies between the listed results.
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
