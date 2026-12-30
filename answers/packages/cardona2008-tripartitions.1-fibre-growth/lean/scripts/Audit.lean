module
public meta import Lean.Elab.Command
import all TripartitionFibres
import all TripartitionFibres.Alignment
import all TripartitionFibres.Anatomy
import all TripartitionFibres.Anchors
import all TripartitionFibres.Assignment
import all TripartitionFibres.ChainWeight
import all TripartitionFibres.Colours
import all TripartitionFibres.Completions
import all TripartitionFibres.Decorations
import all TripartitionFibres.Degrees
import all TripartitionFibres.Donors
import all TripartitionFibres.Fibres
import all TripartitionFibres.Fixed
import all TripartitionFibres.Hasse
import all TripartitionFibres.Insertion
import all TripartitionFibres.Intervals
import all TripartitionFibres.Iso
import all TripartitionFibres.Keys
import all TripartitionFibres.LayerCount
import all TripartitionFibres.LayerData
import all TripartitionFibres.LayerGraph
import all TripartitionFibres.LayerIso
import all TripartitionFibres.LayerSize
import all TripartitionFibres.Layers
import all TripartitionFibres.MatchingDefs
import all TripartitionFibres.Model
import all TripartitionFibres.Multisets
import all TripartitionFibres.Names
import all TripartitionFibres.Paths
import all TripartitionFibres.Permanent
import all TripartitionFibres.Rewire
import all TripartitionFibres.SameSet
import all TripartitionFibres.Schedule
import all TripartitionFibres.Sets
import all TripartitionFibres.Skeleton
import all TripartitionFibres.Solution
import all TripartitionFibres.Spine
import all TripartitionFibres.StageModel
import all TripartitionFibres.Strict
import all TripartitionFibres.WeightedWords
import all TripartitionFibres.Weights
import all TripartitionFibres.Words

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
  [("thm:order", ``TripartitionFibresChallenge.multiset_reach),
   ("thm:permanent", ``TripartitionFibresChallenge.permanent_formula),
   ("lem:factorial", ``TripartitionFibresChallenge.common_multiset_upper_bound),
   ("lem:fixed", ``TripartitionFibresChallenge.completions_distinct),
   ("lem:fixed", ``TripartitionFibresChallenge.all_completions),
   ("thm:exact", ``TripartitionFibresChallenge.completion_fibre),
   ("thm:exact", ``TripartitionFibresChallenge.factorial_common_multiset),
   ("thm:exact", ``TripartitionFibresChallenge.exact_multiset),
   ("thm:slots", ``TripartitionFibresChallenge.common_support_odd_bound),
   ("thm:slots", ``TripartitionFibresChallenge.common_support_upper_bound),
   ("thm:layers", ``TripartitionFibresChallenge.layer_product),
   ("thm:layers", ``TripartitionFibresChallenge.common_support_lower),
   ("lem:weight", ``TripartitionFibresChallenge.path_weight_max),
   ("thm:weight", ``TripartitionFibresChallenge.weighted_multisets),
   ("thm:weight", ``TripartitionFibresChallenge.weighted_sets),
   ("thm:words", ``TripartitionFibresChallenge.support_on_two),
   ("thm:words", ``TripartitionFibresChallenge.infinite_common_support),
   ("thm:words", ``TripartitionFibresChallenge.multiset_on_three),
   ("thm:words", ``TripartitionFibresChallenge.unbounded_multiset_fibres),
   ("thm:words", ``TripartitionFibresChallenge.weighted_infinite),
   ("thm:words", ``TripartitionFibresChallenge.weighted_unbounded),
   ("thm:words", ``TripartitionFibresChallenge.arbitrary_growth),
   ("thm:order", ``TripartitionFibresChallenge.align),
   ("thm:order", ``TripartitionFibresChallenge.Network.top_degree),
   ("thm:order", ``TripartitionFibresChallenge.Aligned.assign),
   ("lem:skeleton", ``TripartitionFibresChallenge.make_skeleton),
   ("thm:slots", ``TripartitionFibresChallenge.Schedule.records_iso),
   ("lem:pivots", ``TripartitionFibresChallenge.Layers.layouts_share),
   ("lem:pivots", ``TripartitionFibresChallenge.Layers.layer_bound),
   ("thm:layers", ``TripartitionFibresChallenge.Layers.expand_hidden),
   ("lem:spine", ``TripartitionFibresChallenge.Spine.arbitrary),
   ("lem:spine", ``TripartitionFibresChallenge.Spine.binary),
   ("lem:spine", ``TripartitionFibresChallenge.Spine.assignments_equal),
   ("lem:fixed", ``TripartitionFibresChallenge.Spine.mass_eq),
   ("lem:fixed", ``TripartitionFibresChallenge.Spine.common_profile),
   ("lem:weight", ``TripartitionFibresChallenge.Network.weight_max)]

elab "#audit_tripartitions" : command => do
  let env ← getEnv
  let included : List Name := [`TripartitionFibres, `TripartitionFibres.Alignment, `TripartitionFibres.Anatomy, `TripartitionFibres.Anchors, `TripartitionFibres.Assignment, `TripartitionFibres.ChainWeight, `TripartitionFibres.Colours, `TripartitionFibres.Completions, `TripartitionFibres.Decorations, `TripartitionFibres.Degrees, `TripartitionFibres.Donors, `TripartitionFibres.Fibres, `TripartitionFibres.Fixed, `TripartitionFibres.Hasse, `TripartitionFibres.Insertion, `TripartitionFibres.Intervals, `TripartitionFibres.Iso, `TripartitionFibres.Keys, `TripartitionFibres.LayerCount, `TripartitionFibres.LayerData, `TripartitionFibres.LayerGraph, `TripartitionFibres.LayerIso, `TripartitionFibres.LayerSize, `TripartitionFibres.Layers, `TripartitionFibres.MatchingDefs, `TripartitionFibres.Model, `TripartitionFibres.Multisets, `TripartitionFibres.Names, `TripartitionFibres.Paths, `TripartitionFibres.Permanent, `TripartitionFibres.Rewire, `TripartitionFibres.SameSet, `TripartitionFibres.Schedule, `TripartitionFibres.Sets, `TripartitionFibres.Skeleton, `TripartitionFibres.Solution, `TripartitionFibres.Spine, `TripartitionFibres.StageModel, `TripartitionFibres.Strict, `TripartitionFibres.WeightedWords, `TripartitionFibres.Weights, `TripartitionFibres.Words]
  let required : List Name := [`TripartitionFibresChallenge.multiset_reach, `TripartitionFibresChallenge.permanent_formula, `TripartitionFibresChallenge.common_multiset_upper_bound, `TripartitionFibresChallenge.completions_distinct, `TripartitionFibresChallenge.all_completions, `TripartitionFibresChallenge.completion_fibre, `TripartitionFibresChallenge.factorial_common_multiset, `TripartitionFibresChallenge.exact_multiset, `TripartitionFibresChallenge.common_support_odd_bound, `TripartitionFibresChallenge.common_support_upper_bound, `TripartitionFibresChallenge.layer_product, `TripartitionFibresChallenge.common_support_lower, `TripartitionFibresChallenge.path_weight_max, `TripartitionFibresChallenge.weighted_multisets, `TripartitionFibresChallenge.weighted_sets, `TripartitionFibresChallenge.support_on_two, `TripartitionFibresChallenge.infinite_common_support, `TripartitionFibresChallenge.multiset_on_three, `TripartitionFibresChallenge.unbounded_multiset_fibres, `TripartitionFibresChallenge.weighted_infinite, `TripartitionFibresChallenge.weighted_unbounded, `TripartitionFibresChallenge.arbitrary_growth]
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

#audit_tripartitions
