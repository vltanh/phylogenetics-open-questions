# Three cards reconstruct directed networks under raw leaf deletion

**Status: Partial. The raw directed deletion theorem is verified in Lean.**

Question: `vaniersel2018-leafreconstructibility.4`.

For every finite acyclic directed network with at least four labelled leaves,
each of indegree one, no unlabelled sink and no internal vertex of indegree
one and outdegree one, at most three leaf cards determine the whole network.
There is no bound on internal degrees, the number of reticulations, or level.
The theorem even permits multiple roots and internal vertices that both merge
and branch. A polynomial-time decoder uses parent equality and vertex degrees,
without a graph-isomorphism oracle.

A raw card deletes one labelled leaf and suppresses vertices of indegree one
and outdegree one. **Unlabelled sinks, unary roots and parallel arcs are retained.**
These conventions are part of the theorem. They differ from the pruned subnet
restriction in Huber et al. (2015), for which counterexamples already exist.
The 2018 discussion does not fully define a directed deletion operation; this
package resolves its natural raw analogue under the stated conventions.

The proof chooses a lowest internal vertex. If it has a unique leaf child,
deleting that leaf exposes a uniquely identifiable unlabelled sink and one
card suffices. Otherwise two of its leaf children form a sibling pair. A
false sibling pair can appear in at most one card, so two witness cards
identify a real pair. Their parent degrees determine the inverse operation
on a third card.

## Deliverables and validation status

- `docs/paper.tex` and `docs/paper.pdf`: mathematical manuscript.
- `checks/raw_decks.py`: constructive decoder and independent graph checks.
- `lean/RawDeck/`: formal proof from finite directed graph definitions.
- `lean/palomar/RawDeck/`: independent Challenge, matching Solution, Comparator
  configuration and Palomar metadata.
- `docs/SOURCES.md`: primary-source and repository audit.
- `docs/VERIFICATION.md`: exact checks performed and paper-to-Lean map.
- `SUBMISSION.md`: project entry points and verification commands.

The independent decoder checks passed 6,542 round trips and 27,878 literal
deletion/suppression comparisons, including parallel arcs and independently
renamed cards. Static checks confirmed identical shared definitions and all
13 Challenge/Solution theorem signatures; metadata passed the official v0.4
schema. See the saved results in `checks/`.

The theorem gives a **suitable** determining set of at most three cards. The
decoder scans the full deck to select its witnesses; this is not a claim that
any three cards or three arbitrary queries suffice.

All 13 original configured targets passed the pinned Lean build, exact axiom
audit, and Comparator with both NanoDa and Lean kernels on December 1, 2026.
The exhaustive audit checks 168 library/Solution declarations and permits only
`propext`, `Classical.choice`, and `Quot.sound`. All 46 original theorem/lemma
headers, mathematical definitions, Challenge statements and Comparator
configuration are preserved. The mathematical
conclusion applies to the stated raw-deletion model with at least four
indegree-one leaves.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument,
implementation, manuscript and Lean formalization. Apache-2.0. See the
repository license.
