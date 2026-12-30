module
public meta import Lean.Elab.Command
import all GreedyAnomaly
import all GreedyAnomaly.Bounds
import all GreedyAnomaly.Defs
import all GreedyAnomaly.Expansion
import all GreedyAnomaly.Graft
import all GreedyAnomaly.GraftModel
import all GreedyAnomaly.Main
import all GreedyAnomaly.Packed
import all GreedyAnomaly.Priorities
import all GreedyAnomaly.Rooted
import all GreedyAnomaly.Solution
import all GreedyAnomaly.Table
import all GreedyAnomaly.Transfer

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
  [("lem:codes", ``GreedyAnomaly.universe_counts),
   ("lem:codes", ``GreedyAnomaly.universe_exact),
   ("lem:codes", ``GreedyAnomaly.rooted_compatibility),
   ("lem:codes", ``GreedyAnomaly.different_compatible_output),
   ("thm:counterexamples", ``GreedyAnomaly.rooted_probability_law),
   ("thm:counterexamples", ``GreedyAnomaly.rooted_exact),
   ("thm:counterexamples", ``GreedyAnomaly.rooted_margins),
   ("thm:counterexamples", ``GreedyAnomaly.msc_probability_law),
   ("thm:counterexamples", ``GreedyAnomaly.exact_comparison_data),
   ("thm:counterexamples", ``GreedyAnomaly.six_taxon_counterexample),
   ("thm:counterexamples", ``GreedyAnomaly.unrooted_margins),
   ("thm:stability", ``GreedyAnomaly.margin_survives),
   ("thm:stability", ``GreedyAnomaly.robust_mode),
   ("thm:stability", ``GreedyAnomaly.robust_split_order),
   ("thm:stability", ``GreedyAnomaly.coordinate_stability),
   ("thm:stability", ``GreedyAnomaly.both_witnesses),
   ("lem:tv", ``GreedyAnomaly.total_variation_tie),
   ("thm:contamination", ``GreedyAnomaly.contamination_bound),
   ("thm:contamination", ``GreedyAnomaly.mixture_stability),
   ("thm:contamination", ``GreedyAnomaly.contamination_stability),
   ("thm:contamination", ``GreedyAnomaly.point_contamination_tie),
   ("lem:graft", ``GreedyAnomaly.graft_hierarchy),
   ("lem:graft", ``GreedyAnomaly.outside_fibers),
   ("lem:graft", ``GreedyAnomaly.graft_feature),
   ("lem:graft", ``GreedyAnomaly.graft_injective),
   ("lem:graft", ``GreedyAnomaly.graft_size),
   ("lem:budget", ``GreedyAnomaly.weighted_budget),
   ("lem:budget", ``GreedyAnomaly.event_bounds),
   ("thm:expansion", ``GreedyAnomaly.expanded_law)]

elab "#verify_greedyanomaly" : command => do
  let env ← getEnv
  let included : List Name := [`GreedyAnomaly,
    `GreedyAnomaly.Bounds,
    `GreedyAnomaly.Defs,
    `GreedyAnomaly.Expansion,
    `GreedyAnomaly.Graft,
    `GreedyAnomaly.GraftModel,
    `GreedyAnomaly.Main,
    `GreedyAnomaly.Packed,
    `GreedyAnomaly.Priorities,
    `GreedyAnomaly.Rooted,
    `GreedyAnomaly.Solution,
    `GreedyAnomaly.Table,
    `GreedyAnomaly.Transfer]
  let required : List Name := [`GreedyAnomalyChallenge.universe_counts,
    `GreedyAnomalyChallenge.universe_exact,
    `GreedyAnomalyChallenge.rooted_compatibility,
    `GreedyAnomalyChallenge.different_compatible_output,
    `GreedyAnomalyChallenge.rooted_probability_law,
    `GreedyAnomalyChallenge.rooted_exact,
    `GreedyAnomalyChallenge.rooted_margins,
    `GreedyAnomalyChallenge.msc_probability_law,
    `GreedyAnomalyChallenge.exact_comparison_data,
    `GreedyAnomalyChallenge.six_taxon_counterexample,
    `GreedyAnomalyChallenge.unrooted_margins,
    `GreedyAnomalyChallenge.margin_survives,
    `GreedyAnomalyChallenge.robust_mode,
    `GreedyAnomalyChallenge.robust_split_order,
    `GreedyAnomalyChallenge.coordinate_stability,
    `GreedyAnomalyChallenge.both_witnesses,
    `GreedyAnomalyChallenge.total_variation_tie,
    `GreedyAnomalyChallenge.contamination_bound,
    `GreedyAnomalyChallenge.mixture_stability,
    `GreedyAnomalyChallenge.contamination_stability,
    `GreedyAnomalyChallenge.point_contamination_tie,
    `GreedyAnomalyChallenge.graft_hierarchy,
    `GreedyAnomalyChallenge.outside_fibers,
    `GreedyAnomalyChallenge.graft_feature,
    `GreedyAnomalyChallenge.graft_injective,
    `GreedyAnomalyChallenge.graft_size,
    `GreedyAnomalyChallenge.weighted_budget,
    `GreedyAnomalyChallenge.event_bounds,
    `GreedyAnomalyChallenge.expanded_law]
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

#verify_greedyanomaly
