module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all CommonLevelOne
import all CommonLevelOne.ClusterDefs
import all CommonLevelOne.Clusters
import all CommonLevelOne.ComponentDefs
import all CommonLevelOne.Components
import all CommonLevelOne.Consequences
import all CommonLevelOne.Defs
import all CommonLevelOne.FaceDefs
import all CommonLevelOne.Faces
import all CommonLevelOne.Gall
import all CommonLevelOne.GallDefs
import all CommonLevelOne.Intervals
import all CommonLevelOne.Main
import all CommonLevelOne.Topology
import all CommonLevelOne.Solution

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
  [("lem:gall", ``CommonLevelOne.Tree.gall_ports),
   ("lem:gall", ``CommonLevelOne.Tree.gall_bind),
   ("lem:gall", ``CommonLevelOne.Network.gall_valid),
   ("lem:topology", ``CommonLevelOne.Tree.iso_clades),
   ("lem:interval", ``CommonLevelOne.Tree.consecutive),
   ("lem:interval", ``CommonLevelOne.Tree.interval_key),
   ("lem:bind", ``CommonLevelOne.Tree.bind_taxa),
   ("lem:bind", ``CommonLevelOne.Tree.bind_valid),
   ("lem:bind", ``CommonLevelOne.Tree.bind_clades),
   ("lem:bind", ``CommonLevelOne.Tree.fork_spans),
   ("lem:bind", ``CommonLevelOne.Network.realized_valid),
   ("lem:bind", ``CommonLevelOne.Network.marked),
   ("lem:mark", ``CommonLevelOne.Network.mark_local),
   ("lem:mark", ``CommonLevelOne.Network.endpoints),
   ("lem:extremes", ``CommonLevelOne.Network.covered),
   ("lem:extremes", ``CommonLevelOne.Network.table),
   ("lem:extremes", ``CommonLevelOne.Network.encode),
   ("lem:visible", ``CommonLevelOne.Network.same_clades),
   ("thm:clusters", ``CommonLevelOne.common_clusters),
   ("lem:edge", ``CommonLevelOne.Equation.compare_correct),
   ("lem:triple", ``CommonLevelOne.Network.eval_realize),
   ("lem:triple", ``CommonLevelOne.Network.queryValid_of_valid),
   ("lem:triple", ``CommonLevelOne.Network.compile_correct),
   ("lem:readout", ``CommonLevelOne.Expr.same_readout_iff),
   ("lem:readout", ``CommonLevelOne.Expr.indicator_correct),
   ("lem:readout", ``CommonLevelOne.checks_iff),
   ("thm:triples", ``CommonLevelOne.common_iff_parity),
   ("thm:triples", ``CommonLevelOne.exists_common_iff_parity),
   ("thm:triples", ``CommonLevelOne.common_triples_iff),
   ("lem:walk", ``CommonLevelOne.signedWalk_sound),
   ("lem:walk", ``CommonLevelOne.odd_closed_walk_obstruction),
   ("thm:feasible", ``CommonLevelOne.append_walk),
   ("thm:feasible", ``CommonLevelOne.reverse_walk),
   ("thm:feasible", ``CommonLevelOne.leader_walk),
   ("thm:feasible", ``CommonLevelOne.leader_none),
   ("thm:feasible", ``CommonLevelOne.common_leader),
   ("thm:feasible", ``CommonLevelOne.feasible_iff_balanced),
   ("thm:feasible", ``CommonLevelOne.joint_iff_balanced),
   ("lem:flips", ``CommonLevelOne.flip_feasible),
   ("lem:flips", ``CommonLevelOne.flip_complete),
   ("lem:cross", ``CommonLevelOne.Tree.laminar),
   ("lem:cross", ``CommonLevelOne.crossing_variable),
   ("lem:centres", ``CommonLevelOne.gall_connected),
   ("thm:face", ``CommonLevelOne.share_projection),
   ("thm:face", ``CommonLevelOne.shared_face),
   ("thm:face", ``CommonLevelOne.gall_face),
   ("thm:count", ``CommonLevelOne.readout_count),
   ("thm:count", ``CommonLevelOne.distinct_common_count),
   ("thm:cost", ``CommonLevelOne.minimum_cost),
   ("thm:cost", ``CommonLevelOne.least_cost)]

elab "#verify_commonlevelone" : command => do
  let env ← getEnv
  let included : List Name := [`CommonLevelOne,
    `CommonLevelOne.ClusterDefs,
    `CommonLevelOne.Clusters,
    `CommonLevelOne.ComponentDefs,
    `CommonLevelOne.Components,
    `CommonLevelOne.Consequences,
    `CommonLevelOne.Defs,
    `CommonLevelOne.FaceDefs,
    `CommonLevelOne.Faces,
    `CommonLevelOne.Gall,
    `CommonLevelOne.GallDefs,
    `CommonLevelOne.Intervals,
    `CommonLevelOne.Main,
    `CommonLevelOne.Topology,
    `CommonLevelOne.Solution]
  let required : List Name := [`CommonLevelOneChallenge.gall_ports,
    `CommonLevelOneChallenge.gall_bind,
    `CommonLevelOneChallenge.gall_valid,
    `CommonLevelOneChallenge.iso_clades,
    `CommonLevelOneChallenge.consecutive,
    `CommonLevelOneChallenge.interval_key,
    `CommonLevelOneChallenge.bind_taxa,
    `CommonLevelOneChallenge.bind_valid,
    `CommonLevelOneChallenge.bind_clades,
    `CommonLevelOneChallenge.fork_spans,
    `CommonLevelOneChallenge.realized_valid,
    `CommonLevelOneChallenge.marked,
    `CommonLevelOneChallenge.mark_local,
    `CommonLevelOneChallenge.endpoints,
    `CommonLevelOneChallenge.covered,
    `CommonLevelOneChallenge.table,
    `CommonLevelOneChallenge.encode,
    `CommonLevelOneChallenge.same_clades,
    `CommonLevelOneChallenge.common_clusters,
    `CommonLevelOneChallenge.compare_correct,
    `CommonLevelOneChallenge.eval_realize,
    `CommonLevelOneChallenge.queryValid_of_valid,
    `CommonLevelOneChallenge.compile_correct,
    `CommonLevelOneChallenge.same_readout_iff,
    `CommonLevelOneChallenge.indicator_correct,
    `CommonLevelOneChallenge.checks_iff,
    `CommonLevelOneChallenge.common_iff_parity,
    `CommonLevelOneChallenge.exists_common_iff_parity,
    `CommonLevelOneChallenge.common_triples_iff,
    `CommonLevelOneChallenge.signedWalk_sound,
    `CommonLevelOneChallenge.odd_closed_walk_obstruction,
    `CommonLevelOneChallenge.append_walk,
    `CommonLevelOneChallenge.reverse_walk,
    `CommonLevelOneChallenge.leader_walk,
    `CommonLevelOneChallenge.leader_none,
    `CommonLevelOneChallenge.common_leader,
    `CommonLevelOneChallenge.feasible_iff_balanced,
    `CommonLevelOneChallenge.joint_iff_balanced,
    `CommonLevelOneChallenge.flip_feasible,
    `CommonLevelOneChallenge.flip_complete,
    `CommonLevelOneChallenge.laminar,
    `CommonLevelOneChallenge.crossing_variable,
    `CommonLevelOneChallenge.gall_connected,
    `CommonLevelOneChallenge.share_projection,
    `CommonLevelOneChallenge.shared_face,
    `CommonLevelOneChallenge.gall_face,
    `CommonLevelOneChallenge.readout_count,
    `CommonLevelOneChallenge.distinct_common_count,
    `CommonLevelOneChallenge.minimum_cost,
    `CommonLevelOneChallenge.least_cost]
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

#verify_commonlevelone
