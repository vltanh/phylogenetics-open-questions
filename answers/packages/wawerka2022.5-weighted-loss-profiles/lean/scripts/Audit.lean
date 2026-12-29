module
public meta import Lean.Elab.Command
import all WeightedLoss
import all WeightedLoss.Assignment
import all WeightedLoss.Certificates
import all WeightedLoss.Defs
import all WeightedLoss.Disputes
import all WeightedLoss.Frontier
import all WeightedLoss.GraphSearch
import all WeightedLoss.Lifting
import all WeightedLoss.Network
import all WeightedLoss.NetworkDefs
import all WeightedLoss.Profiles
import all WeightedLoss.Reach
import all WeightedLoss.Search
import all WeightedLoss.SearchDefs
import all WeightedLoss.Solution
import all WeightedLoss.Survival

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
  [("lem:event", ``WeightedLoss.event_sum_loss_identity),
   ("lem:root", ``WeightedLoss.At.root_kept),
   ("thm:regular", ``WeightedLoss.regular_at),
   ("thm:regular", ``WeightedLoss.regular_down),
   ("thm:regular", ``WeightedLoss.regular_weighted_at),
   ("thm:lift", ``WeightedLoss.switching_lower_bound),
   ("thm:lift", ``WeightedLoss.weighted_lower_bound),
   ("prop:recurrence", ``WeightedLoss.at_branch_scores),
   ("prop:recurrence", ``WeightedLoss.down_branch_scores),
   ("prop:recurrence", ``WeightedLoss.down_unary_scores),
   ("thm:profiles", ``WeightedLoss.profile_covers),
   ("thm:profiles", ``WeightedLoss.profile_convolution),
   ("thm:profiles", ``WeightedLoss.profile_union),
   ("thm:profiles", ``WeightedLoss.weighted_profile_representative),
   ("thm:profiles", ``WeightedLoss.finite_profile_card),
   ("thm:work", ``WeightedLoss.convolution_work_identity),
   ("thm:work", ``WeightedLoss.profile_scan_work),
   ("thm:work", ``WeightedLoss.branching_call_count),
   ("lem:event", ``WeightedLoss.event_weighted_identity),
   ("thm:assign", ``WeightedLoss.assign_prune),
   ("thm:assign", ``WeightedLoss.assign_vars),
   ("thm:assign", ``WeightedLoss.displayed_split),
   ("thm:survive", ``WeightedLoss.access_survives),
   ("thm:survive", ``WeightedLoss.displayed_bound),
   ("thm:survive", ``WeightedLoss.supports_realized),
   ("thm:dispute", ``WeightedLoss.consistent_iff),
   ("thm:dispute", ``WeightedLoss.dispute_active),
   ("thm:dispute", ``WeightedLoss.pivot_exists),
   ("thm:pareto", ``WeightedLoss.pareto_below),
   ("thm:pareto", ``WeightedLoss.frontier_union),
   ("thm:pareto", ``WeightedLoss.frontier_profile),
   ("thm:pareto", ``WeightedLoss.ready_exact),
   ("thm:search", ``WeightedLoss.search_terminates),
   ("thm:search", ``WeightedLoss.search_exact),
   ("thm:search", ``WeightedLoss.search_calls),
   ("thm:search", ``WeightedLoss.search_weighted),
   ("thm:covered", ``WeightedLoss.network_covered),
   ("thm:restrict", ``WeightedLoss.assign_covered),
   ("thm:local", ``WeightedLoss.local_termination),
   ("thm:local", ``WeightedLoss.local_refinement),
   ("thm:local", ``WeightedLoss.network_search)]

elab "#verify_weightedloss" : command => do
  let env ← getEnv
  let included : List Name := [`WeightedLoss, `WeightedLoss.Assignment, `WeightedLoss.Certificates, `WeightedLoss.Defs, `WeightedLoss.Disputes, `WeightedLoss.Frontier, `WeightedLoss.GraphSearch, `WeightedLoss.Lifting, `WeightedLoss.Network, `WeightedLoss.NetworkDefs, `WeightedLoss.Profiles, `WeightedLoss.Reach, `WeightedLoss.Search, `WeightedLoss.SearchDefs, `WeightedLoss.Solution, `WeightedLoss.Survival]
  let required : List Name := [`WeightedLossChallenge.event_sum_loss_identity, `WeightedLossChallenge.root_survival, `WeightedLossChallenge.regular_at, `WeightedLossChallenge.regular_down, `WeightedLossChallenge.regular_weighted_at, `WeightedLossChallenge.switching_lower_bound, `WeightedLossChallenge.weighted_lower_bound, `WeightedLossChallenge.at_branch_scores, `WeightedLossChallenge.down_branch_scores, `WeightedLossChallenge.down_unary_scores, `WeightedLossChallenge.profile_covers, `WeightedLossChallenge.profile_convolution, `WeightedLossChallenge.profile_union, `WeightedLossChallenge.weighted_profile_representative, `WeightedLossChallenge.finite_profile_card, `WeightedLossChallenge.convolution_work_identity, `WeightedLossChallenge.profile_scan_work, `WeightedLossChallenge.branching_call_count, `WeightedLossChallenge.event_weighted_identity, `WeightedLossChallenge.assign_prune, `WeightedLossChallenge.assign_vars, `WeightedLossChallenge.displayed_split, `WeightedLossChallenge.access_survives, `WeightedLossChallenge.displayed_bound, `WeightedLossChallenge.supports_realized, `WeightedLossChallenge.consistent_iff, `WeightedLossChallenge.dispute_active, `WeightedLossChallenge.pivot_exists, `WeightedLossChallenge.pareto_below, `WeightedLossChallenge.frontier_union, `WeightedLossChallenge.frontier_profile, `WeightedLossChallenge.ready_exact, `WeightedLossChallenge.search_terminates, `WeightedLossChallenge.search_exact, `WeightedLossChallenge.search_calls, `WeightedLossChallenge.search_weighted, `WeightedLossChallenge.network_covered, `WeightedLossChallenge.assign_covered, `WeightedLossChallenge.local_termination, `WeightedLossChallenge.local_refinement, `WeightedLossChallenge.network_search]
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

#verify_weightedloss
