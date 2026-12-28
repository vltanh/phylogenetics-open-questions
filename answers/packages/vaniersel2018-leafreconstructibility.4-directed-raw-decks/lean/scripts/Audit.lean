import RawDeck.Solution

/-! Axiom reports for the canonical and independent theorem targets. -/

#print axioms RawDeck.indegree_card
#print axioms RawDeckChallenge.indegree_card
#print axioms RawDeck.outdegree_nonsuppress
#print axioms RawDeckChallenge.outdegree_nonsuppress
#print axioms RawDeck.outdegree_suppress
#print axioms RawDeckChallenge.outdegree_suppress
#print axioms RawDeck.card_no_unary
#print axioms RawDeckChallenge.card_no_unary
#print axioms RawDeck.terminal_alternative
#print axioms RawDeckChallenge.terminal_alternative
#print axioms RawDeck.siblings_survive
#print axioms RawDeckChallenge.siblings_survive
#print axioms RawDeck.false_sibling_unique
#print axioms RawDeckChallenge.false_sibling_unique
#print axioms RawDeck.two_cards_recognize
#print axioms RawDeckChallenge.two_cards_recognize
#print axioms RawDeck.detect_suppression
#print axioms RawDeckChallenge.detect_suppression
#print axioms RawDeck.one_card_determines
#print axioms RawDeckChallenge.one_card_determines
#print axioms RawDeck.sibling_three_cards
#print axioms RawDeckChallenge.sibling_three_cards
#print axioms RawDeck.three_card_reconstruction
#print axioms RawDeckChallenge.three_card_reconstruction
#print axioms RawDeck.full_deck_reconstruction
#print axioms RawDeckChallenge.full_deck_reconstruction

open Lean Elab Command

elab "#auditRawDeck" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`RawDeck).isPrefixOf moduleName && moduleName != `RawDeck.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditRawDeck
