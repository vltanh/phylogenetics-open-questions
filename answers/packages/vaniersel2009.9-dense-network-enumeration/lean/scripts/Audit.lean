module
public meta import Lean.Elab.Command
import all DenseEnumeration
import all DenseEnumeration.Block
import all DenseEnumeration.Clusters
import all DenseEnumeration.Cost
import all DenseEnumeration.Defs
import all DenseEnumeration.Homes
import all DenseEnumeration.Paths
import all DenseEnumeration.Plan
import all DenseEnumeration.Rank
import all DenseEnumeration.Results
import all DenseEnumeration.Solution
import all DenseEnumeration.Specification

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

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

meta def paperResults : List (String × Name) :=
  [("sn", ``DenseEnumeration.laminar),
   ("sn", ``DenseEnumeration.sn_count),
   ("sn", ``DenseEnumeration.sn_count_total),
   ("sn", ``DenseEnumeration.generating_pair),
   ("home", ``DenseEnumeration.home_choice_bound),
   ("home", ``DenseEnumeration.homes_for_profile),
   ("home", ``DenseEnumeration.home_localization),
   ("side", ``DenseEnumeration.side_for_profile),
   ("side", ``DenseEnumeration.side_localization),
   ("side", ``DenseEnumeration.side_candidates),
   ("rank", ``DenseEnumeration.rank_bijection),
   ("rank", ``DenseEnumeration.cost_bijection),
   ("rank", ``DenseEnumeration.mixed_radix),
   ("rank", ``DenseEnumeration.reachable_cost),
   ("rank", ``DenseEnumeration.ranked_models),
   ("rank", ``DenseEnumeration.iso_hybrid_count),
   ("rank", ``DenseEnumeration.ranked_by_cost)]

elab "#verify_denseenumeration" : command => do
  let env ← getEnv
  let included : List Name := [`DenseEnumeration, `DenseEnumeration.Block, `DenseEnumeration.Clusters, `DenseEnumeration.Cost, `DenseEnumeration.Defs, `DenseEnumeration.Homes, `DenseEnumeration.Paths, `DenseEnumeration.Plan, `DenseEnumeration.Rank, `DenseEnumeration.Results, `DenseEnumeration.Solution, `DenseEnumeration.Specification]
  let required : List Name := [`DenseEnumerationChallenge.laminar, `DenseEnumerationChallenge.sn_count, `DenseEnumerationChallenge.sn_count_total, `DenseEnumerationChallenge.generating_pair, `DenseEnumerationChallenge.home_choice_bound, `DenseEnumerationChallenge.homes_for_profile, `DenseEnumerationChallenge.home_localization, `DenseEnumerationChallenge.side_for_profile, `DenseEnumerationChallenge.side_localization, `DenseEnumerationChallenge.side_candidates, `DenseEnumerationChallenge.rank_bijection, `DenseEnumerationChallenge.cost_bijection, `DenseEnumerationChallenge.mixed_radix, `DenseEnumerationChallenge.reachable_cost, `DenseEnumerationChallenge.ranked_models, `DenseEnumerationChallenge.iso_hybrid_count, `DenseEnumerationChallenge.ranked_by_cost]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_denseenumeration
