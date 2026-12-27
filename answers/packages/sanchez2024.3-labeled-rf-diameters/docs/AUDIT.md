# Independent checks and source review

## Completed

1. Read the exact WABI 2024 and journal 2025 definitions and diameter question. Confirmed unrooted trees, internal degree at least three, equal-label ELRF topology moves, and arbitrary-label LRF insertions.
2. Compared with Briand et al. 2020 and 2022. Credited the earlier ELRF upper bound, claimed sharp example and mixed-tree contraction algorithm, and the known general LRF island formula.
3. Derived the central quartet path case analysis independently in the research agent and the integrating agent. Neutral branches, moving branch vertices, star-to-resolved expansions, and resolved-to-star contractions were included.
4. Ran `caterpillar_formula.py`: complete literal edit graphs with 2, 14, 162, and 2,622 states for three through six leaves; all-pairs ELRF diameters through five leaves; 336 opposed-caterpillar color pairs through six leaves; LRF all-zero/all-one witnesses. The shortest-path routine uses breadth-first search only, not the proposed formula or run invariant. Both orientations of LRF node insertion are included.
5. The integrating agent independently ran `quartet_projection.py`, using actual adjacency-list graphs rather than the rooted tuple representation. It checked 2,798 colored states, 7,112 legal topology edits, 9,910 flips, and 1,860 star/shape transitions for a fixed quartet in trees with four through six leaves. Other leaves provide neutral branches.
6. Prepared and text-synchronized eleven Palomar target signatures with the canonical proof sources. Checked pinned source API names where used, including `List.length_eq_one_iff` and `Finset.card_insert_le`.

Machine-readable receipts are `checks/formula_verification.json` and `checks/quartet_projection_verification.json`. The root's schema, packaging, and manuscript-render checks may be recorded separately when integrated.

## Verification limits

No Lean compilation or kernel audit was run. `lean/scripts/Audit.lean` is prepared for later execution. The proofs are source-reviewed drafts and could contain elaboration issues. There are no proof holes in the research modules or Solution; the Challenge intentionally has one hole per target. Standard expected Mathlib axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The full-tree geometric projection and construction/runtime details are manuscript proofs, not Lean theorems. Finite graph checks test their local cases but are not a universal proof. The formal scope is recorded without ambiguity in `ALIGNMENT.md` and the paper.

## Main pitfalls explicitly avoided

- A proposed full-star route is not used as a lower-bound hypothesis.
- A resolved quartet cannot have a singleton central word.
- The potential is defined for all three quartet topologies and for stars, so repeated star visits and topology changes do not invalidate telescoping.
- LRF expansions can introduce new labels. The lower bound charges expansions plus substitutions instead of claiming every path needs a substitution.
- The result concerns the published unrestricted labeled-tree space, not reconciliations constrained by a fixed species tree.
