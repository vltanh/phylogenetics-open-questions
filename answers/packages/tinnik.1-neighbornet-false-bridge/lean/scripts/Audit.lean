module
public meta import Lean.Elab.Command
import all FalseBridge
import all FalseBridge.Closure
import all FalseBridge.Coalescent
import all FalseBridge.Cut
import all FalseBridge.CutDefs
import all FalseBridge.Defs
import all FalseBridge.Graph
import all FalseBridge.Main
import all FalseBridge.Margin
import all FalseBridge.Ordering
import all FalseBridge.Projection
import all FalseBridge.Recovery
import all FalseBridge.Solution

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
  [("thm:model", ``FalseBridge.binary_degrees),
   ("thm:model", ``FalseBridge.clock_positive),
   ("thm:model", ``FalseBridge.positive_parameters),
   ("thm:model", ``FalseBridge.inheritance_normalized),
   ("thm:model", ``FalseBridge.graph_connected),
   ("thm:model", ``FalseBridge.bridge_certificate),
   ("thm:model", ``FalseBridge.core_certificate),
   ("thm:model", ``FalseBridge.switching_paths),
   ("thm:model", ``FalseBridge.displayed_table),
   ("thm:model", ``FalseBridge.switching_four_point),
   ("thm:model", ``FalseBridge.coalescent_table),
   ("thm:model", ``FalseBridge.cf_probability),
   ("thm:model", ``FalseBridge.cut_rows),
   ("thm:model", ``FalseBridge.cut_majority_gap),
   ("thm:model", ``FalseBridge.blob_minimum_gap),
   ("thm:model", ``FalseBridge.no_quartet_anomalies),
   ("thm:model", ``FalseBridge.population_distance),
   ("thm:model", ``FalseBridge.sharp_blob_margin),
   ("thm:failure", ``FalseBridge.selection_trace),
   ("thm:failure", ``FalseBridge.cluster_transition_trace),
   ("thm:failure", ``FalseBridge.expansion_trace),
   ("thm:failure", ``FalseBridge.canonical_order),
   ("thm:failure", ``FalseBridge.design_entries),
   ("thm:failure", ``FalseBridge.projection_certificate),
   ("thm:failure", ``FalseBridge.projection_value_real),
   ("thm:failure", ``FalseBridge.inverse_roundtrip),
   ("thm:failure", ``FalseBridge.objective_gap),
   ("thm:failure", ``FalseBridge.projection_optimal),
   ("thm:failure", ``FalseBridge.projection_unique),
   ("thm:failure", ``FalseBridge.projection_bridges),
   ("thm:failure", ``FalseBridge.input_conflict),
   ("thm:failure", ``FalseBridge.noncircular_certificate),
   ("thm:failure", ``FalseBridge.finite_failure),
   ("prop:stable", ``FalseBridge.minimum_stable),
   ("prop:stable", ``FalseBridge.decisions_stable),
   ("thm:cut", ``FalseBridge.row_payment),
   ("thm:cut", ``FalseBridge.row_bound),
   ("thm:cut", ``FalseBridge.matrix_cut),
   ("thm:cut", ``FalseBridge.cut_characterization),
   ("thm:cut", ``FalseBridge.representation_invariant),
   ("thm:cut", ``FalseBridge.matrix_deficit),
   ("prop:gap", ``FalseBridge.row_gap),
   ("prop:gap", ``FalseBridge.cut_threshold),
   ("lem:laminar", ``FalseBridge.pair_closure),
   ("lem:laminar", ``FalseBridge.pair_laminar),
   ("lem:laminar", ``FalseBridge.pair_generation),
   ("thm:recovery", ``FalseBridge.anchored_exclusive),
   ("thm:recovery", ``FalseBridge.anchored_closed),
   ("thm:recovery", ``FalseBridge.recover_by_pairs),
   ("cor:audit", ``FalseBridge.contraction_audit),
   ("cor:audit", ``FalseBridge.example_cut_audit),
   ("cor:audit", ``FalseBridge.example_saturation)]

elab "#verify_falsebridge" : command => do
  let env ← getEnv
  let included : List Name := [`FalseBridge, `FalseBridge.Closure, `FalseBridge.Coalescent, `FalseBridge.Cut, `FalseBridge.CutDefs, `FalseBridge.Defs, `FalseBridge.Graph, `FalseBridge.Main, `FalseBridge.Margin, `FalseBridge.Ordering, `FalseBridge.Projection, `FalseBridge.Recovery, `FalseBridge.Solution]
  let required : List Name := [`FalseBridgeChallenge.binary_degrees, `FalseBridgeChallenge.clock_positive, `FalseBridgeChallenge.positive_parameters, `FalseBridgeChallenge.inheritance_normalized, `FalseBridgeChallenge.graph_connected, `FalseBridgeChallenge.bridge_certificate, `FalseBridgeChallenge.core_certificate, `FalseBridgeChallenge.switching_paths, `FalseBridgeChallenge.displayed_table, `FalseBridgeChallenge.switching_four_point, `FalseBridgeChallenge.coalescent_table, `FalseBridgeChallenge.cf_probability, `FalseBridgeChallenge.cut_rows, `FalseBridgeChallenge.cut_majority_gap, `FalseBridgeChallenge.blob_minimum_gap, `FalseBridgeChallenge.no_quartet_anomalies, `FalseBridgeChallenge.population_distance, `FalseBridgeChallenge.sharp_blob_margin, `FalseBridgeChallenge.selection_trace, `FalseBridgeChallenge.cluster_transition_trace, `FalseBridgeChallenge.expansion_trace, `FalseBridgeChallenge.canonical_order, `FalseBridgeChallenge.design_entries, `FalseBridgeChallenge.projection_certificate, `FalseBridgeChallenge.projection_value_real, `FalseBridgeChallenge.inverse_roundtrip, `FalseBridgeChallenge.objective_gap, `FalseBridgeChallenge.projection_optimal, `FalseBridgeChallenge.projection_unique, `FalseBridgeChallenge.projection_bridges, `FalseBridgeChallenge.input_conflict, `FalseBridgeChallenge.noncircular_certificate, `FalseBridgeChallenge.finite_failure, `FalseBridgeChallenge.minimum_stable, `FalseBridgeChallenge.decisions_stable, `FalseBridgeChallenge.row_payment, `FalseBridgeChallenge.row_bound, `FalseBridgeChallenge.matrix_cut, `FalseBridgeChallenge.cut_characterization, `FalseBridgeChallenge.representation_invariant, `FalseBridgeChallenge.matrix_deficit, `FalseBridgeChallenge.row_gap, `FalseBridgeChallenge.cut_threshold, `FalseBridgeChallenge.pair_closure, `FalseBridgeChallenge.pair_laminar, `FalseBridgeChallenge.pair_generation, `FalseBridgeChallenge.anchored_exclusive, `FalseBridgeChallenge.anchored_closed, `FalseBridgeChallenge.recover_by_pairs, `FalseBridgeChallenge.contraction_audit, `FalseBridgeChallenge.example_cut_audit, `FalseBridgeChallenge.example_saturation]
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

#verify_falsebridge
