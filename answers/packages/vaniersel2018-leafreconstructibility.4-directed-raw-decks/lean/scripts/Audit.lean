module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all RawDeck
import all RawDeck.Counts
import all RawDeck.Defs
import all RawDeck.Inverse
import all RawDeck.Isomorphism
import all RawDeck.Main
import all RawDeck.Parity
import all RawDeck.ParityDefs
import all RawDeck.Sample
import all RawDeck.Witness
import all RawDeck.Solution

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
  [("lem:degrees", ``RawDeck.indegree_card),
   ("lem:degrees", ``RawDeck.outdegree_nonsuppress),
   ("lem:degrees", ``RawDeck.outdegree_suppress),
   ("lem:degrees", ``RawDeck.card_no_unary),
   ("lem:terminal", ``RawDeck.terminal_alternative),
   ("lem:siblings", ``RawDeck.siblings_survive),
   ("lem:siblings", ``RawDeck.false_sibling_unique),
   ("lem:siblings", ``RawDeck.two_cards_recognize),
   ("lem:detect", ``RawDeck.detect_suppression),
   ("prop:one", ``RawDeck.one_card_determines),
   ("prop:three", ``RawDeck.sibling_three_cards),
   ("thm:three", ``RawDeck.three_card_reconstruction),
   ("cor:deck", ``RawDeck.full_deck_reconstruction),
   ("lem:siblings", ``RawDeck.sibling_parent_unchanged),
   ("lem:siblings", ``RawDeck.false_sibling_shape),
   ("lem:detect", ``RawDeck.witness_degrees),
   ("prop:one", ``RawDeck.card_sink_only),
   ("lem:lift", ``RawDeck.lift_retained),
   ("lem:lift", ``RawDeck.lift_suppressed),
   ("prop:sample", ``RawDeck.sampled_witnesses),
   ("lem:toggle", ``RawDeck.toggle_accepts),
   ("lem:toggle", ``RawDeck.toggle_bit),
   ("lem:toggle", ``RawDeck.word_pair),
   ("lem:network", ``RawDeck.layered_reduced),
   ("lem:network", ``RawDeck.layered_admissible),
   ("lem:network", ``RawDeck.layered_profile),
   ("lem:network", ``RawDeck.separate_paths),
   ("lem:network", ``RawDeck.layered_shortcuts),
   ("lem:proper", ``RawDeck.swap_active),
   ("lem:proper", ``RawDeck.swap_edges),
   ("lem:proper", ``RawDeck.swap_taxa),
   ("lem:proper", ``RawDeck.layered_restrictions),
   ("lem:odd", ``RawDeck.no_forward),
   ("thm:profile", ``RawDeck.prescribed_failure)]

elab "#verify_rawdeck" : command => do
  let env ← getEnv
  let included : List Name := [`RawDeck,
    `RawDeck.Counts,
    `RawDeck.Defs,
    `RawDeck.Inverse,
    `RawDeck.Isomorphism,
    `RawDeck.Main,
    `RawDeck.Parity,
    `RawDeck.ParityDefs,
    `RawDeck.Sample,
    `RawDeck.Witness,
    `RawDeck.Solution]
  let required : List Name := [`RawDeckChallenge.indegree_card,
    `RawDeckChallenge.outdegree_nonsuppress,
    `RawDeckChallenge.outdegree_suppress,
    `RawDeckChallenge.card_no_unary,
    `RawDeckChallenge.terminal_alternative,
    `RawDeckChallenge.siblings_survive,
    `RawDeckChallenge.false_sibling_unique,
    `RawDeckChallenge.two_cards_recognize,
    `RawDeckChallenge.detect_suppression,
    `RawDeckChallenge.one_card_determines,
    `RawDeckChallenge.sibling_three_cards,
    `RawDeckChallenge.three_card_reconstruction,
    `RawDeckChallenge.full_deck_reconstruction,
    `RawDeckChallenge.sibling_parent_unchanged,
    `RawDeckChallenge.false_sibling_shape,
    `RawDeckChallenge.witness_degrees,
    `RawDeckChallenge.card_sink_only,
    `RawDeckChallenge.lift_retained,
    `RawDeckChallenge.lift_suppressed,
    `RawDeckChallenge.sampled_witnesses,
    `RawDeckChallenge.toggle_accepts,
    `RawDeckChallenge.toggle_bit,
    `RawDeckChallenge.word_pair,
    `RawDeckChallenge.layered_reduced,
    `RawDeckChallenge.layered_admissible,
    `RawDeckChallenge.layered_profile,
    `RawDeckChallenge.separate_paths,
    `RawDeckChallenge.layered_shortcuts,
    `RawDeckChallenge.swap_active,
    `RawDeckChallenge.swap_edges,
    `RawDeckChallenge.swap_taxa,
    `RawDeckChallenge.layered_restrictions,
    `RawDeckChallenge.no_forward,
    `RawDeckChallenge.prescribed_failure]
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

#verify_rawdeck
