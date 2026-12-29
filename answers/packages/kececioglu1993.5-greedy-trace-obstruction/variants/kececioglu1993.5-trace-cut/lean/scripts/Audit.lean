module
public meta import Lean.Elab.Command
import all TraceCut
import all TraceCut.Defs
import all TraceCut.Greedy
import all TraceCut.GridDefs
import all TraceCut.GridFlexible
import all TraceCut.GridFrontier
import all TraceCut.GridOrder
import all TraceCut.GridScore
import all TraceCut.GridWitness
import all TraceCut.Lookahead
import all TraceCut.Optimum
import all TraceCut.Solution
import all TraceCut.Structure
import all TraceCut.Windows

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
  [("prop:structure", ``TraceCut.structural_certificate),
   ("thm:opt", ``TraceCut.score_upper_bound),
   ("thm:opt", ``TraceCut.greedy_score),
   ("thm:opt", ``TraceCut.left_witness_score),
   ("thm:opt", ``TraceCut.right_witness_score),
   ("thm:opt", ``TraceCut.optimum_exact),
   ("lem:cuts", ``TraceCut.immediate_component_graph_empty),
   ("lem:cuts", ``TraceCut.full_order_left_to_anchors),
   ("lem:cuts", ``TraceCut.full_order_anchors_to_left),
   ("lem:cuts", ``TraceCut.cut_left),
   ("lem:cuts", ``TraceCut.cut_right),
   ("lem:cuts", ``TraceCut.cut_bridge),
   ("lem:cuts", ``TraceCut.cut_rightBridge),
   ("lem:cuts", ``TraceCut.minimum_column_unique),
   ("lem:cuts", ``TraceCut.choose_column_is_minimum),
   ("thm:policy", ``TraceCut.burn_prefix_all_left),
   ("thm:policy", ``TraceCut.anchor_minimum_unique),
   ("thm:policy", ``TraceCut.greedy_certificate),
   ("cor:no-factor", ``TraceCut.unit_total),
   ("cor:no-factor", ``TraceCut.unit_optimum),
   ("cor:no-factor", ``TraceCut.unit_greedy_score),
   ("cor:no-factor", ``TraceCut.no_constant_factor),
   ("cor:no-factor", ``TraceCut.unit_goods_small),
   ("cor:reverse", ``TraceCut.forward_reverse_scores),
   ("cor:reverse", ``TraceCut.no_constant_factor_bidirectional),
   ("cor:reverse", ``TraceCut.reversed_weights_small),
   ("thm:walk", ``TraceCut.canonical_step),
   ("thm:walk", ``TraceCut.canonical_walk),
   ("thm:walk", ``TraceCut.walk_separates),
   ("thm:walk", ``TraceCut.walk_bound),
   ("thm:walk", ``TraceCut.adaptive_anchor_cost),
   ("thm:walk", ``TraceCut.adaptive_anchor_gap),
   ("thm:horizon", ``TraceCut.horizon_candidate),
   ("thm:horizon", ``TraceCut.horizon_bound),
   ("thm:horizon", ``TraceCut.horizon_run),
   ("thm:horizon", ``TraceCut.horizon_cost),
   ("thm:horizon", ``TraceCut.horizon_gap),
   ("prop:pair", ``TraceCut.grid_pairwise),
   ("prop:pair", ``TraceCut.grid_reverse),
   ("thm:grid", ``TraceCut.grid_pair_bound),
   ("thm:grid", ``TraceCut.grid_totals),
   ("thm:grid", ``TraceCut.schedule_scores),
   ("thm:grid", ``TraceCut.alternative_scores),
   ("thm:grid", ``TraceCut.grid_optimal),
   ("lem:source", ``TraceCut.lead_unreachable),
   ("lem:source", ``TraceCut.grid_sources),
   ("thm:source", ``TraceCut.forced_prefix),
   ("thm:source", ``TraceCut.forced_score),
   ("thm:source", ``TraceCut.grid_attain),
   ("thm:source", ``TraceCut.grid_cost),
   ("thm:flexible", ``TraceCut.guard_barrier),
   ("thm:flexible", ``TraceCut.adaptive_separation),
   ("thm:flexible", ``TraceCut.adaptive_cost),
   ("cor:gap", ``TraceCut.unity_gap),
   ("cor:gap", ``TraceCut.fixed_size_gap)]

elab "#verify_tracecut" : command => do
  let env ← getEnv
  let included : List Name := [`TraceCut,
    `TraceCut.Defs,
    `TraceCut.Greedy,
    `TraceCut.GridDefs,
    `TraceCut.GridFlexible,
    `TraceCut.GridFrontier,
    `TraceCut.GridOrder,
    `TraceCut.GridScore,
    `TraceCut.GridWitness,
    `TraceCut.Lookahead,
    `TraceCut.Optimum,
    `TraceCut.Solution,
    `TraceCut.Structure,
    `TraceCut.Windows]
  let required : List Name := [`TraceCutChallenge.structural_certificate,
    `TraceCutChallenge.score_upper_bound,
    `TraceCutChallenge.greedy_score,
    `TraceCutChallenge.left_witness_score,
    `TraceCutChallenge.right_witness_score,
    `TraceCutChallenge.optimum_exact,
    `TraceCutChallenge.immediate_component_graph_empty,
    `TraceCutChallenge.full_order_left_to_anchors,
    `TraceCutChallenge.full_order_anchors_to_left,
    `TraceCutChallenge.cut_left,
    `TraceCutChallenge.cut_right,
    `TraceCutChallenge.cut_bridge,
    `TraceCutChallenge.cut_rightBridge,
    `TraceCutChallenge.minimum_column_unique,
    `TraceCutChallenge.choose_column_is_minimum,
    `TraceCutChallenge.burn_prefix_all_left,
    `TraceCutChallenge.anchor_minimum_unique,
    `TraceCutChallenge.greedy_certificate,
    `TraceCutChallenge.unit_total,
    `TraceCutChallenge.unit_optimum,
    `TraceCutChallenge.unit_greedy_score,
    `TraceCutChallenge.no_constant_factor,
    `TraceCutChallenge.unit_goods_small,
    `TraceCutChallenge.forward_reverse_scores,
    `TraceCutChallenge.no_constant_factor_bidirectional,
    `TraceCutChallenge.reversed_weights_small,
    `TraceCutChallenge.canonical_step,
    `TraceCutChallenge.canonical_walk,
    `TraceCutChallenge.walk_separates,
    `TraceCutChallenge.walk_bound,
    `TraceCutChallenge.adaptive_anchor_cost,
    `TraceCutChallenge.adaptive_anchor_gap,
    `TraceCutChallenge.horizon_candidate,
    `TraceCutChallenge.horizon_bound,
    `TraceCutChallenge.horizon_run,
    `TraceCutChallenge.horizon_cost,
    `TraceCutChallenge.horizon_gap,
    `TraceCutChallenge.grid_pairwise,
    `TraceCutChallenge.grid_reverse,
    `TraceCutChallenge.grid_pair_bound,
    `TraceCutChallenge.grid_totals,
    `TraceCutChallenge.schedule_scores,
    `TraceCutChallenge.alternative_scores,
    `TraceCutChallenge.grid_optimal,
    `TraceCutChallenge.lead_unreachable,
    `TraceCutChallenge.grid_sources,
    `TraceCutChallenge.forced_prefix,
    `TraceCutChallenge.forced_score,
    `TraceCutChallenge.grid_attain,
    `TraceCutChallenge.grid_cost,
    `TraceCutChallenge.guard_barrier,
    `TraceCutChallenge.adaptive_separation,
    `TraceCutChallenge.adaptive_cost,
    `TraceCutChallenge.unity_gap,
    `TraceCutChallenge.fixed_size_gap]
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

#verify_tracecut
