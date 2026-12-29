module
public meta import Lean.Elab.Command
import all StrictSupernetwork
import all StrictSupernetwork.Defs
import all StrictSupernetwork.Guarantee
import all StrictSupernetwork.Inflation
import all StrictSupernetwork.Internal
import all StrictSupernetwork.Main
import all StrictSupernetwork.OrderDefs
import all StrictSupernetwork.Orders
import all StrictSupernetwork.RunDefs
import all StrictSupernetwork.Slots
import all StrictSupernetwork.Termination
import all StrictSupernetwork.Solution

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
  [("thm:main", ``StrictSupernetwork.input_trees_valid),
   ("thm:main", ``StrictSupernetwork.source_algorithm_trace),
   ("thm:main", ``StrictSupernetwork.strict_counterexample),
   ("thm:main", ``StrictSupernetwork.exact_strict_output),
   ("lem:persistence", ``StrictSupernetwork.full_first_persists),
   ("lem:persistence", ``StrictSupernetwork.full_second_persists),
   ("lem:persistence", ``StrictSupernetwork.trace_persistence),
   ("lem:persistence", ``StrictSupernetwork.stationary_full),
   ("thm:bound", ``StrictSupernetwork.move_progress),
   ("thm:bound", ``StrictSupernetwork.trace_bound),
   ("thm:bound", ``StrictSupernetwork.finish_after),
   ("lem:internal", ``StrictSupernetwork.crossing_internal),
   ("lem:internal", ``StrictSupernetwork.raw_internal),
   ("lem:internal", ``StrictSupernetwork.LegalMove.internal),
   ("thm:minimal", ``StrictSupernetwork.small_internal_static),
   ("thm:minimal", ``StrictSupernetwork.four_taxa),
   ("lem:frozen", ``StrictSupernetwork.frozen),
   ("lem:choices", ``StrictSupernetwork.internal_choices),
   ("lem:choices", ``StrictSupernetwork.two_full),
   ("lem:choices", ``StrictSupernetwork.classify_unanimous),
   ("lem:choices", ``StrictSupernetwork.universal_pendants),
   ("thm:orders", ``StrictSupernetwork.terminal_choice),
   ("thm:orders", ``StrictSupernetwork.profile_outputs),
   ("thm:orders", ``StrictSupernetwork.all_choices),
   ("lem:lift", ``StrictSupernetwork.inflate_tree_encoding),
   ("lem:lift", ``StrictSupernetwork.inflate_support),
   ("lem:lift", ``StrictSupernetwork.lift_initial),
   ("lem:lift", ``StrictSupernetwork.lift_trace),
   ("thm:inflation", ``StrictSupernetwork.inflated_run),
   ("thm:blocks", ``StrictSupernetwork.arbitrary_block_counterexample),
   ("thm:blocks", ``StrictSupernetwork.quartet_inflation),
   ("thm:blocks", ``StrictSupernetwork.large_sides),
   ("thm:coverage", ``StrictSupernetwork.four_cell_coverage_suffices),
   ("thm:coverage", ``StrictSupernetwork.local_encoding),
   ("thm:coverage", ``StrictSupernetwork.exact_coverage),
   ("thm:display", ``StrictSupernetwork.display_rule),
   ("thm:display", ``StrictSupernetwork.display_trace),
   ("thm:display", ``StrictSupernetwork.common_tree)]

elab "#verify_triangleregions" : command => do
  let env ← getEnv
  let included : List Name := [`StrictSupernetwork, `StrictSupernetwork.Defs, `StrictSupernetwork.Guarantee, `StrictSupernetwork.Inflation, `StrictSupernetwork.Internal, `StrictSupernetwork.Main, `StrictSupernetwork.OrderDefs, `StrictSupernetwork.Orders, `StrictSupernetwork.RunDefs, `StrictSupernetwork.Slots, `StrictSupernetwork.Termination, `StrictSupernetwork.Solution]
  let required : List Name := [`StrictSupernetworkChallenge.input_trees_valid, `StrictSupernetworkChallenge.source_algorithm_trace, `StrictSupernetworkChallenge.strict_counterexample, `StrictSupernetworkChallenge.exact_strict_output, `StrictSupernetworkChallenge.full_first_persists, `StrictSupernetworkChallenge.full_second_persists, `StrictSupernetworkChallenge.trace_persistence, `StrictSupernetworkChallenge.stationary_full, `StrictSupernetworkChallenge.move_progress, `StrictSupernetworkChallenge.trace_bound, `StrictSupernetworkChallenge.finish_after, `StrictSupernetworkChallenge.crossing_internal, `StrictSupernetworkChallenge.raw_internal, `StrictSupernetworkChallenge.internal_step, `StrictSupernetworkChallenge.small_internal_static, `StrictSupernetworkChallenge.four_taxa, `StrictSupernetworkChallenge.frozen, `StrictSupernetworkChallenge.internal_choices, `StrictSupernetworkChallenge.two_full, `StrictSupernetworkChallenge.classify_unanimous, `StrictSupernetworkChallenge.universal_pendants, `StrictSupernetworkChallenge.terminal_choice, `StrictSupernetworkChallenge.profile_outputs, `StrictSupernetworkChallenge.all_choices, `StrictSupernetworkChallenge.inflate_tree_encoding, `StrictSupernetworkChallenge.inflate_support, `StrictSupernetworkChallenge.lift_initial, `StrictSupernetworkChallenge.lift_trace, `StrictSupernetworkChallenge.inflated_run, `StrictSupernetworkChallenge.arbitrary_block_counterexample, `StrictSupernetworkChallenge.quartet_inflation, `StrictSupernetworkChallenge.large_sides, `StrictSupernetworkChallenge.four_cell_coverage_suffices, `StrictSupernetworkChallenge.local_encoding, `StrictSupernetworkChallenge.exact_coverage, `StrictSupernetworkChallenge.display_rule, `StrictSupernetworkChallenge.display_trace, `StrictSupernetworkChallenge.common_tree]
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

#verify_triangleregions
