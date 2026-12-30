module
public meta import Lean.Elab.Command
import all OutgroupRestriction
import all OutgroupRestriction.ArmDefs
import all OutgroupRestriction.Arms
import all OutgroupRestriction.Bridge
import all OutgroupRestriction.BridgeDefs
import all OutgroupRestriction.CardDefs
import all OutgroupRestriction.Defs
import all OutgroupRestriction.ExampleDefs
import all OutgroupRestriction.Examples
import all OutgroupRestriction.Graph
import all OutgroupRestriction.Lift
import all OutgroupRestriction.Main
import all OutgroupRestriction.Marked
import all OutgroupRestriction.Profile
import all OutgroupRestriction.ProfileDefs
import all OutgroupRestriction.Solution
import all OutgroupRestriction.Trace
import all OutgroupRestriction.WordDefs
import all OutgroupRestriction.Words
import all OutgroupRestriction.General
import all OutgroupRestriction.PinDefs
import all OutgroupRestriction.Pin
import all OutgroupRestriction.FrameDefs
import all OutgroupRestriction.Frame
import all OutgroupRestriction.Levels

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
  [("thm:commute", ``OutgroupRestrictionProof.rooted_orientation_unique),
   ("thm:commute", ``OutgroupRestrictionProof.force_orientation),
   ("thm:commute", ``OutgroupRestrictionProof.marked_inverse),
   ("lem:nested", ``OutgroupRestrictionProof.nested_agreement),
   ("lem:nested", ``OutgroupRestrictionProof.ordinary_to_deletions),
   ("prop:loss", ``OutgroupRestrictionProof.rooted_witness_counts),
   ("prop:loss", ``OutgroupRestrictionProof.witness_two_attachment_collapse),
   ("prop:loss", ``OutgroupRestrictionProof.restriction_witness),
   ("thm:exists", ``OutgroupRestrictionProof.level_one_leaves),
   ("thm:exists", ``OutgroupRestrictionProof.no_source_examples),
   ("thm:local", ``OutgroupRestrictionProof.padded_witness_bound),
   ("thm:local", ``OutgroupRestrictionProof.eligible_iff_padded_checks),
   ("thm:local", ``OutgroupRestrictionProof.local_from_branches),
   ("thm:local", ``OutgroupRestrictionProof.common_sources),
   ("lem:cuts", ``OutgroupRestrictionProof.common_cuts),
   ("lem:diamond", ``OutgroupRestrictionProof.loss_budget),
   ("lem:diamond", ``OutgroupRestrictionProof.diamond_unique),
   ("lem:protected", ``OutgroupRestrictionProof.two_protected),
   ("lem:traces", ``OutgroupRestrictionProof.decode_traces),
   ("lem:traces", ``OutgroupRestrictionProof.trace_rigidity),
   ("lem:traces", ``OutgroupRestrictionProof.one_probe_ambiguous),
   ("thm:lift", ``OutgroupRestrictionProof.trim_trace),
   ("thm:lift", ``OutgroupRestrictionProof.lift_cards),
   ("thm:marked", ``OutgroupRestrictionProof.marked_transfer),
   ("thm:marked", ``OutgroupRestrictionProof.marked_queries),
   ("thm:marked", ``OutgroupRestrictionProof.marked_family),
   ("lem:ports", ``OutgroupRestrictionProof.source_budget),
   ("lem:orders", ``OutgroupRestrictionProof.pair_sample),
   ("lem:orders", ``OutgroupRestrictionProof.directed_order),
   ("lem:orders", ``OutgroupRestrictionProof.exchangeable_arms),
   ("thm:unmarked", ``OutgroupRestrictionProof.terminal_profile),
   ("thm:transfer", ``OutgroupRestrictionProof.semi_transfer),
   ("thm:transfer", ``OutgroupRestrictionProof.exclude_higher),
   ("prop:sharp", ``OutgroupRestrictionProof.reversal_binary),
   ("prop:sharp", ``OutgroupRestrictionProof.reversal_distinct),
   ("prop:sharp", ``OutgroupRestrictionProof.marked_distinct),
   ("prop:sharp", ``OutgroupRestrictionProof.reversal_cards),
   ("prop:sharp", ``OutgroupRestrictionProof.unmarked_card),
   ("lem:words", ``OutgroupRestrictionProof.words_unique),
   ("lem:charges", ``OutgroupRestrictionProof.charge_bound),
   ("thm:decks", ``OutgroupRestrictionProof.deck_unique),
   ("thm:general", ``OutgroupRestrictionProof.arbitrary_marked),
   ("lem:frame", ``OutgroupRestrictionProof.frame_pad),
   ("lem:pin", ``OutgroupRestrictionProof.pin_orbits),
   ("lem:sides", ``OutgroupRestrictionProof.parent_bound),
   ("lem:sides", ``OutgroupRestrictionProof.align_sides),
   ("lem:sides", ``OutgroupRestrictionProof.frame_recovery),
   ("thm:alltransfer", ``OutgroupRestrictionProof.general_transfer),
   ("thm:alllevels", ``OutgroupRestrictionProof.rooted_arity),
   ("thm:alllevels", ``OutgroupRestrictionProof.all_levels),
   ("thm:general", ``OutgroupRestrictionProof.anchored_transfer),
   ("thm:alllevels", ``OutgroupRestrictionProof.all_reduced)]

elab "#verify_outgroup" : command => do
  let env ← getEnv
  let included : List Name := [`OutgroupRestriction, `OutgroupRestriction.ArmDefs, `OutgroupRestriction.Arms, `OutgroupRestriction.Bridge, `OutgroupRestriction.BridgeDefs, `OutgroupRestriction.CardDefs, `OutgroupRestriction.Defs, `OutgroupRestriction.ExampleDefs, `OutgroupRestriction.Examples, `OutgroupRestriction.Graph, `OutgroupRestriction.Lift, `OutgroupRestriction.Main, `OutgroupRestriction.Marked, `OutgroupRestriction.Profile, `OutgroupRestriction.ProfileDefs, `OutgroupRestriction.Solution, `OutgroupRestriction.Trace, `OutgroupRestriction.WordDefs, `OutgroupRestriction.Words, `OutgroupRestriction.General, `OutgroupRestriction.PinDefs, `OutgroupRestriction.Pin, `OutgroupRestriction.FrameDefs, `OutgroupRestriction.Frame, `OutgroupRestriction.Levels]
  let required : List Name := [`OutgroupRestriction.rooted_orientation_unique, `OutgroupRestriction.force_orientation, `OutgroupRestriction.marked_inverse, `OutgroupRestriction.nested_agreement, `OutgroupRestriction.ordinary_to_deletions, `OutgroupRestriction.rooted_witness_counts, `OutgroupRestriction.witness_two_attachment_collapse, `OutgroupRestriction.restriction_witness, `OutgroupRestriction.level_one_leaves, `OutgroupRestriction.no_source_examples, `OutgroupRestriction.padded_witness_bound, `OutgroupRestriction.eligible_iff_padded_checks, `OutgroupRestriction.local_from_branches, `OutgroupRestriction.common_sources, `OutgroupRestriction.common_cuts, `OutgroupRestriction.loss_budget, `OutgroupRestriction.diamond_unique, `OutgroupRestriction.two_protected, `OutgroupRestriction.decode_traces, `OutgroupRestriction.trace_rigidity, `OutgroupRestriction.one_probe_ambiguous, `OutgroupRestriction.trim_trace, `OutgroupRestriction.lift_cards, `OutgroupRestriction.marked_transfer, `OutgroupRestriction.marked_queries, `OutgroupRestriction.marked_family, `OutgroupRestriction.source_budget, `OutgroupRestriction.pair_sample, `OutgroupRestriction.directed_order, `OutgroupRestriction.exchangeable_arms, `OutgroupRestriction.terminal_profile, `OutgroupRestriction.semi_transfer, `OutgroupRestriction.exclude_higher, `OutgroupRestriction.reversal_binary, `OutgroupRestriction.reversal_distinct, `OutgroupRestriction.marked_distinct, `OutgroupRestriction.reversal_cards, `OutgroupRestriction.unmarked_card, `OutgroupRestriction.words_unique, `OutgroupRestriction.charge_bound, `OutgroupRestriction.deck_unique, `OutgroupRestriction.arbitrary_marked, `OutgroupRestriction.frame_pad, `OutgroupRestriction.pin_orbits, `OutgroupRestriction.parent_bound, `OutgroupRestriction.align_sides, `OutgroupRestriction.frame_recovery, `OutgroupRestriction.general_transfer, `OutgroupRestriction.rooted_arity, `OutgroupRestriction.all_levels, `OutgroupRestriction.anchored_transfer, `OutgroupRestriction.all_reduced]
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

#verify_outgroup
