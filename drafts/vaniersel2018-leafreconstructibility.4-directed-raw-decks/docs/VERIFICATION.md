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
Challenge and Solution replayed successfully in Comparator with both NanoDa
and Lean default kernels on December 1, 2026. The expanded
`lean/scripts/Audit.lean` rejects unpermitted axioms across all 168
library/Solution declarations; this exhaustive check also passed. Actual
evidence hashes appear in `checks/kernel-verification.json`.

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


## Source-literal integration review (December 1, 2026)

**Catalogue status remains Partial; the original PR stays open.**
The primary published 2018 source, Section 10, p.2065, asks about
leaf-reconstructibility of directed acyclic phylogenetic networks with a
single root and labelled leaves. It does not supply a full directed
deletion convention there. Its earlier Sections 3 and 8 use distinct raw
and cleaned undirected observations. The present theorem chooses one
explicit raw directed convention and assumes at least four indegree-one
labelled leaves; it does not determine all possible readings of the
unqualified directed question.

Huber et al. (2015, online 2014) already give nonuniqueness for pruned
induced subnets on every proper leaf subset. Their restriction starts at
the lowest stable ancestor, discards vertices outside retained paths, and
removes degeneracies and parallel arcs. Erdős et al. (2019), Section 2.1,
explicitly explain why those rooted/pruned counterexamples cannot simply
be transferred to raw leaf deletion. Thus that negative literature result
is credited but does not make this positive raw theorem a literature answer
to the whole catalogue question.

The original source PDF has SHA-256 `bd2f0af725d5ba551639d60cd338c67a0ce9f1f9f1b665dd0a7c6bc29253c219`.
All 46 original theorem/lemma headers, finite graph definitions, Challenge
file and Comparator configuration match the immutable PR snapshot exactly.
Solution wrappers also match after removing their updated verification
comment. No proof or mathematical statement was changed in this replay;
only the audit, verification records and documentation were extended.
The proof route remains the manuscript's terminal-vertex alternative,
two-card sibling recognition, degree detection, and lifted inverse
isomorphisms. Parent multisets represent arc multiplicity literally and
the leaf-parent map imposes exactly one incoming arc per labelled leaf.
The claims about a polynomial decoder and its implementation are outside
the numbered Lean targets.

A fresh primary-source/literature screen found no published version of the
present raw directed three-card theorem. The imported question map assigns
this exact question only to #379; the packages for .7 and .9 concern
different reconstruction questions. This is bounded screening rather than
a proof of originality. The raw snapshot remains immutable, and no
external registry acceptance or human peer review is represented.
