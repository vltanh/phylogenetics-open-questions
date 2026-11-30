# Verification and statement alignment

## Scope

The paper proves a theorem about the raw directed deck in its
definitions. The Lean source follows that proof from finite parent multisets,
leaf-parent maps and a topological-height acyclicity condition. It does not
assume recoverability, a cherry-existence axiom, an inverse algorithm, or the
desired isomorphism conclusion.

Each labelled leaf has indegree one. Internal arc multiplicities are literal;
cards retain unlabelled sinks, unary roots and parallel arcs. Rooted networks
are included, but several sources are also permitted. A permutation of natural
numbers represents finite internal-vertex renaming. The proof explicitly
extends card permutations when a suppressed parent is reinserted.

## Checks performed

- Mathematical and source review by the authoring agent and two other agents.
- Static API inspection against Mathlib v4.37.0-rc1, commit
  31ce06eaadf4a200c0e1407c5f10953cf606b8f8: finite-sum bijections, erase-sum
  identities, singleton multisets, degree counts and permutation swaps.
- Byte-for-byte shared-definition equality between Challenge and Defs.
- Equality of all 13 Challenge/Solution target signatures and corresponding
  proof-library signatures; no Solution import of Challenge.
- Lexical proof-source scan for admissions, custom axioms and unsafe shortcuts.
  Challenge intentionally contains 13 theorem placeholders.
- Official formalization.yaml v0.4 schema validation.
- PDF rendering and visual inspection.
- Independent executable checks; exact counts are in checks/results.json.

The graph checker passed **6,542 round trips**: 4,228 one-card and 2,314 sibling
recoveries. It compared 27,878 cards against literal vertex deletion followed
by repeated (1,1) suppression, checked 47,031 sibling conditions and 26,527
suppression decisions, and independently renamed every input card. The output
isomorphism verifier is a complete backtracking search, with colour refinement
used only for pruning. The decoder itself does not call this verifier.

These are test-instance counts, not distinct isomorphism types. The bounded
families are exhaustive over topologically ordered cores as described in the
paper, followed by 200 larger seeded cases. Finite checking tests the model
and implementation; it does not establish the unbounded theorem.

## Compiled proof checks

The pinned build `lake build RawDeck Palomar` passed with Lean 4.37.0-rc1 and
Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All 13 original
targets passed the axiom audit in the canonical proof library and the Solution.
The proofs use only `propext`, `Quot.sound` and `Classical.choice`. The independent
Challenge and Solution replayed successfully in sandboxed Comparator with the
default Lean kernel. NanoDa is enabled in the bundled configuration.

The source repairs clarify multiset count rewrites, acyclic sibling witnesses,
and the isomorphism and inverse calculations. The graph definitions and all 13
configured theorem signatures match the original submission.

## Paper-to-Lean correspondence

Declarations below are in namespace RawDeck. The Palomar Solution restates
the principal declarations in namespace RawDeckChallenge.

| Paper | Lean declarations | Module |
|---|---|---|
| Theorem 1.1 | three_card_reconstruction | Main |
| Corollary 1.2 | full_deck_reconstruction | Main |
| Lemma 2.1 | indegree_card, outdegree_nonsuppress, outdegree_suppress, card_no_unary | Counts |
| Lemma 2.2 | terminal_alternative | Witness |
| Lemma 3.1 | siblings_survive, false_sibling_unique, two_cards_recognize | Witness |
| Lemma 3.2 | witness_degrees, detect_suppression | Witness |
| Proposition 4.1 | card_sink_only, one_card_determines | Inverse |
| Proposition 4.2 | lift_retained, lift_suppressed, sibling_three_cards | Isomorphism, Inverse, Main |

The card formula is justified by the degree identities and card_no_unary:
deletion first alters only the deleted leaf's parent; one local suppression
leaves no further (1,1) vertex. This is the paper's literal raw operation,
without the stronger pruning used by induced-subnet literature.

## Limits

The theorem supplies a **suitable** determining set of at most three cards.
It does not say every three cards work or three arbitrary queries suffice.
The decoder scans the full deck to find witnesses, then reconstructs using
the chosen cards. Complexity and the executable decoder are discussed outside
the numbered formal theorem scope.

No sharpness result or theorem for fewer than four leaves is claimed.
Labelled leaves with several parents, or deletion that prunes sinks, removes
unary roots, or merges parallel arcs, are outside the theorem.

