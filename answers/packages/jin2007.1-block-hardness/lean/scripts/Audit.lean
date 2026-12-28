module
public meta import Lean.Elab.Command
import all FixedTreeParsimony
import all FixedTreeParsimony.Addresses
import all FixedTreeParsimony.Backbone
import all FixedTreeParsimony.Budget
import all FixedTreeParsimony.Buds
import all FixedTreeParsimony.Clocks
import all FixedTreeParsimony.Codes
import all FixedTreeParsimony.CutDefs
import all FixedTreeParsimony.Decode
import all FixedTreeParsimony.Defs
import all FixedTreeParsimony.Draw
import all FixedTreeParsimony.Events
import all FixedTreeParsimony.Lower
import all FixedTreeParsimony.Main
import all FixedTreeParsimony.Paint
import all FixedTreeParsimony.Paths
import all FixedTreeParsimony.Pendant
import all FixedTreeParsimony.Resolve
import all FixedTreeParsimony.Restriction
import all FixedTreeParsimony.Screen
import all FixedTreeParsimony.Separate
import all FixedTreeParsimony.Solution
import all FixedTreeParsimony.Strands
import all FixedTreeParsimony.Tables
import all FixedTreeParsimony.Temporal
import all FixedTreeParsimony.Tests
import all FixedTreeParsimony.Toggle
import all FixedTreeParsimony.Trails
import all FixedTreeParsimony.Upper
import all FixedTreeParsimony.Wiring
import all FixedTreeParsimony.Words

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
  [("lem:graft", ``FixedTreeParsimony.temporal_graft),
   ("thm:ordinary", ``FixedTreeParsimony.single_block_reduction),
   ("lem:star", ``FixedTreeParsimony.three_component_cost),
   ("lem:screen", ``FixedTreeParsimony.wiring_screen),
   ("lem:encoding", ``FixedTreeParsimony.encoding_size),
   ("lem:pendant", ``FixedTreeParsimony.cut_certificate),
   ("lem:floor", ``FixedTreeParsimony.cut_floor),
   ("thm:choice", ``FixedTreeParsimony.partition_cut),
   ("cor:cut", ``FixedTreeParsimony.fixed_tree_cut),
   ("cor:rows", ``FixedTreeParsimony.distinct_cut),
   ("lem:bands", ``FixedTreeParsimony.clock_bands),
   ("lem:billing", ``FixedTreeParsimony.arc_factorization),
   ("lem:messages", ``FixedTreeParsimony.message_minimum),
   ("lem:switch", ``FixedTreeParsimony.one_transfer_switchings),
   ("lem:budget", ``FixedTreeParsimony.quadratic_budget),
   ("lem:screen", ``FixedTreeParsimony.screening),
   ("lem:screen", ``FixedTreeParsimony.Wiring.bills),
   ("lem:screen", ``FixedTreeParsimony.Wiring.toll),
   ("lem:screen", ``FixedTreeParsimony.min_positive),
   ("lem:encoding", ``FixedTreeParsimony.Cut.base_labels),
   ("lem:encoding", ``FixedTreeParsimony.Cut.length_data),
   ("lem:encoding", ``FixedTreeParsimony.Cut.score_total),
   ("lem:encoding", ``FixedTreeParsimony.Cut.sample),
   ("lem:force", ``FixedTreeParsimony.Cut.force_bounds),
   ("lem:force", ``FixedTreeParsimony.Cut.must_hit),
   ("lem:force", ``FixedTreeParsimony.Cut.decode),
   ("lem:force", ``FixedTreeParsimony.Cut.saturation),
   ("lem:force", ``FixedTreeParsimony.Cut.force_ne),
   ("lem:tests", ``FixedTreeParsimony.Cut.test_floor),
   ("lem:tests", ``FixedTreeParsimony.Cut.guard_cost),
   ("lem:tests", ``FixedTreeParsimony.Cut.opposing),
   ("lem:tests", ``FixedTreeParsimony.Cut.tests_bill),
   ("lem:floor", ``FixedTreeParsimony.Cut.cut_lower),
   ("lem:pendant", ``FixedTreeParsimony.Cut.cut_upper),
   ("lem:pendant", ``FixedTreeParsimony.Cut.legal),
   ("lem:pendant", ``FixedTreeParsimony.Cut.pendant),
   ("lem:pendant", ``FixedTreeParsimony.Cut.total_cost),
   ("lem:pendant", ``FixedTreeParsimony.Cut.force_cost),
   ("lem:pendant", ``FixedTreeParsimony.Cut.test_cost),
   ("cor:rows", ``FixedTreeParsimony.Cut.singleton_floor),
   ("cor:rows", ``FixedTreeParsimony.Cut.singleton_cost),
   ("cor:rows", ``FixedTreeParsimony.Cut.super_fit),
   ("cor:rows", ``FixedTreeParsimony.Cut.singleton_recover),
   ("lem:graft", ``FixedTreeParsimony.Graft.draw),
   ("lem:graft", ``FixedTreeParsimony.Graft.legal),
   ("lem:graft", ``FixedTreeParsimony.Graft.displays),
   ("lem:graft", ``FixedTreeParsimony.Graft.select_eq),
   ("lem:resolve", ``FixedTreeParsimony.Resolve.resolve),
   ("lem:resolve", ``FixedTreeParsimony.anchored_parcel),
   ("lem:resolve", ``FixedTreeParsimony.switching_lower),
   ("lem:resolve", ``FixedTreeParsimony.Wiring.transport),
   ("thm:ordinary", ``FixedTreeParsimony.pad_parcel),
   ("thm:ordinary", ``FixedTreeParsimony.dummy_upper),
   ("lem:budget", ``FixedTreeParsimony.Budget.quadratic),
   ("lem:budget", ``FixedTreeParsimony.Budget.layer_anchor),
   ("lem:budget", ``FixedTreeParsimony.Budget.sharing),
   ("lem:bands", ``FixedTreeParsimony.Clocks.compress),
   ("lem:bands", ``FixedTreeParsimony.Clocks.expand),
   ("lem:billing", ``FixedTreeParsimony.recover_toggle),
   ("lem:billing", ``FixedTreeParsimony.switch_toggle),
   ("lem:billing", ``FixedTreeParsimony.toggle_cost)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`FixedTreeParsimony, `FixedTreeParsimony.Addresses, `FixedTreeParsimony.Backbone, `FixedTreeParsimony.Budget, `FixedTreeParsimony.Buds, `FixedTreeParsimony.Clocks, `FixedTreeParsimony.Codes, `FixedTreeParsimony.CutDefs, `FixedTreeParsimony.Decode, `FixedTreeParsimony.Defs, `FixedTreeParsimony.Draw, `FixedTreeParsimony.Events, `FixedTreeParsimony.Lower, `FixedTreeParsimony.Main, `FixedTreeParsimony.Paint, `FixedTreeParsimony.Paths, `FixedTreeParsimony.Pendant, `FixedTreeParsimony.Resolve, `FixedTreeParsimony.Restriction, `FixedTreeParsimony.Screen, `FixedTreeParsimony.Separate, `FixedTreeParsimony.Solution, `FixedTreeParsimony.Strands, `FixedTreeParsimony.Tables, `FixedTreeParsimony.Temporal, `FixedTreeParsimony.Tests, `FixedTreeParsimony.Toggle, `FixedTreeParsimony.Trails, `FixedTreeParsimony.Upper, `FixedTreeParsimony.Wiring, `FixedTreeParsimony.Words]
  let required : List Name := [`FixedTreeParsimonyChallenge.temporal_graft, `FixedTreeParsimonyChallenge.single_block_reduction, `FixedTreeParsimonyChallenge.three_component_cost, `FixedTreeParsimonyChallenge.wiring_screen, `FixedTreeParsimonyChallenge.encoding_size, `FixedTreeParsimonyChallenge.cut_certificate, `FixedTreeParsimonyChallenge.cut_floor, `FixedTreeParsimonyChallenge.partition_cut, `FixedTreeParsimonyChallenge.fixed_tree_cut, `FixedTreeParsimonyChallenge.distinct_cut, `FixedTreeParsimonyChallenge.clock_bands, `FixedTreeParsimonyChallenge.arc_factorization, `FixedTreeParsimonyChallenge.message_minimum, `FixedTreeParsimonyChallenge.one_transfer_switchings, `FixedTreeParsimonyChallenge.quadratic_budget]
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

#audit_covered
