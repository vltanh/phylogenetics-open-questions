# Source, model and proof review

Reviewed 1 December 2026 against PR #561, head
`f2efac02caeea74e53fb0ba87f8b47776ceaeef9`.

## Literal source and published answers

Gramm and Niedermeier's CPM 2001 paper, Section 9, p. 255, asks for further reductions in the MQI search tree in its worst-case bound and in experiments. The model is a complete set with exactly one preferred resolved topology for each four-taxon subset, an unrooted binary labelled output tree, and a budget on inconsistent quartets. The source gives a `4^k` fixed-parameter search and discusses practical pruning. The question does not require a particular later leaf-insertion algorithm or a universal wall-clock speedup.

The full published [Chang–Lin–Rossmanith paper](https://doi.org/10.1007/s00224-009-9165-y), Section 3, pp. 349–351, describes branching over the 15 resolutions of an inconsistent quintet. The fixed reference taxon reduces the consistency list to O(n^4) quintets. A candidate solution induces one of these resolutions, so the branches cover it; marking fixed quartets prevents revisiting earlier changes. Each branch consumes its Hamming distance from the input quintet. The 228 inconsistent five-coordinate vectors give worst-case branching number below 3.0446. Updating the affected quintets costs O(n) per bounded-size change, yielding Theorem 6's `O(3.0446^k n+n^4)` bound. Sections 4 and 5 give further published improvements. The independent companion checker regenerates all 15 quintet profiles from unrooted graphs and verifies every one of the 228 branching inequalities at the exact rational `15223/5000`, with maximum sum
`817497197959109410000/817525366300231152343 < 1`.

The full published [Wu–You–Lin paper](https://doi.org/10.1007/11557067_6), pp. 70–72, explicitly refines the GN conflict-based search. It maintains conflicts and fixed/changeable quartet lists, prunes with a conflict lower bound and chooses branches through greedy lookahead. Theorem 6 preserves the original asymptotic bound. Section 4, pp. 72–75, compares the algorithms on complete synthetic quartet tables and a real 30-taxon dataset; it reports improved practical search performance. Those historical experimental reports were inspected, rather than independently rerun using their original executables. This directly addresses the source's experimental direction. The independent leaf-placement objective in this package is different from that conflict bound and branch-selection rule.

[Lin's 2026 preprint](https://arxiv.org/abs/2611.01569) reports a stronger logarithm-free subexponential algorithm. This review does not rely on its unreviewed full proof to establish the historical literature answer. Quartet puzzling and [Arasti–Mirarab](https://doi.org/10.1186/s13015-024-00257-3) provide prior quartet-scored placements; neither citation is presented as proving the joint restricted minimum, its tie count, and the complete separating family in this package.

The original historical request therefore has verified published theoretical and experimental answers. Our additional exact insertion-search bound/counting/separation result remains a complete unpublished **Claimed** extension. Machine verification does not establish literature publication or priority for it. No matching earlier package supplying this same complete result was identified in the catalogue/PR search; this is a bounded duplicate search, not a novelty guarantee.

## Model correspondence and target preservation

The original `Defs.lean` is byte-identical to the PR. All 25 definitions, the `BTree` datatype and `Costs` abbreviation are copied independently into Challenge; Challenge imports Mathlib and does not import the proof library. `Costs` uses natural numbers. The rooted binary tuple on positive labels represents the unrooted tree with taxon 0 attached to the root edge. `sites` lists every insertion edge, including that outgroup edge. `proper` enforces distinct labels, absence of the outgroup among the input labels, and at least four backbone taxa. `code` uses sorted quartet labels and the split order `ab|cd`, `ac|bd`, `ad|bc`.

The retained objective includes precisely the backbone quartets and quartets with three backbone anchors and one outside label. The costs of all other quartets are nonnegative, so this is an admissible bound for the complete objective. All comparison tests prune only above the budget, preserving ties. `exact_count` counts the original insertion-generated list. Reversing insertions by deleting the last inserted label and suppressing its degree-two vertex gives the paper's bijection to distinct abstract unrooted trees; this abstract graph/isomorphism correspondence is a mathematical proof rather than an extra Lean theorem target.

All ten original theorem headers are preserved after two necessary syntactic repairs: quote the reserved binder `over`, and put spaces between comparison symbols and `internal` to prevent `<i`/`≤i` being lexed as a different notation. No assumption, quantifier, cost definition or conclusion was weakened. `checks/target-fidelity.json` records the original and current headers and source hashes. The header parser includes the entire `separated` statement, including both internal `let` assignments. It does not truncate at those assignments.

## Completion of the four original obligations

| Original target | Concrete proof supplied |
| --- | --- |
| `exact_projection` | Restriction preserves every retained quartet code. A constructed original-edge map sends actual insertion sites to backbone edges. Its positive fibres realize every independent edge choice. The retained objective splits into disjoint old observations and the new leaf's placement cost. Induction gives both the lower bound and an attaining actual full tree. |
| `monotone_bound` | Choose an attaining full extension of the child. It is a parent extension; its child retained observations contain the parent's. Nonnegativity and the exact minimum give monotonicity. |
| `exact_count` | Every original-edge fibre has `2s+1` insertion sites after `s` assignments to that region. An extension attains the sum of independent minima exactly when each assignment is minimizing. Grouping actual sites by their original edge gives precisely the original weighted assignment sum. |
| `separated` | Symbolic finite quartet calculations establish all 15 private profiles for each label `x≥4`. Every profile pays at least two against `(0,1,2,0)`; the first backbone has an attaining edge. Exact projection constructs a full tree attaining `2t`, then its remaining quartet codes complete the unit-cost table. All three initial lower bounds exceed `2t−1`. A separate induction counts all surviving prefixes whenever `choose(r,4)` fits the budget. |

The supporting modules are `Tree`, `Regions`, `State`, `Objectives`, `Minima`, `Projection`, `Counting`, `SearchSize`, `Private` and `Complete`. `RegionInv` is constructed at the original backbone and preserved by each valid insertion; it is not an added hypothesis of any original target. Finite computations use kernel reduction and `decide +kernel`, with explicit sorted-quartet lemmas. There is no `native_decide`, custom axiom, admitted solution theorem, or assumed realization oracle.

The remaining six original targets also compile. Proof repairs include the odd-product update arithmetic and the closed five-label certificate. The paper's nonnegative-real extension, dynamic-program arithmetic/bit bounds and analytic superpolynomial consequence are mathematical deductions outside the ten original Lean declarations. This is a stated formalization boundary. For the last consequence, choosing `r=floor(t^(1/4))` makes `choose(r,4)≤2t−1` for all sufficiently large `t`, while `log((2r−5)!!)` grows on the order of `r log r`, faster than every constant multiple of `log t`.

## Reproducible verification

Lean is pinned to `v4.37.0-rc1`, and the manifest pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The original uncompiled 4.36 draft was ported to that shared pinned environment without changing its mathematical definitions or intended statements.

- Full build and all ten selected-target axiom audits pass in batch 3862.
- The enforcing whole-library audit covers 581 declarations in the library and Solution, including private declarations. It allows only `propext`, `Classical.choice`, and `Quot.sound`.
- A single sandboxed Comparator invocation exits 0 and records acceptance by both NanoDa and Lean's default kernel for all ten original targets.
- The original checker reproduces the 81 private-word distances, 18 complete seven-leaf tables, all accepted trees and ties, 54 restricted minimum/count comparisons, and the five separating examples. Node totals are 19,170 versus 2,316; witness totals are `18,74,132,233,480` versus three.
- The independent checker reconstructs unrooted graphs and determines quartet codes using additive pairwise distances. It checks 945 distinct seven-leaf distance matrices, 33,075 quartet codes, 36 accepted sets, 54 minimum/tie counts, and complete witness optima for one, two and three outsiders. It independently checks the published 2010 branching table with exact fractions.
- The source/fidelity/schema checker enforces original headers and copied definitions, proof hygiene, exact pins and v0.4 metadata. The deterministic archive checker verifies each member and the complete archive checksum.

Only Challenge has ten intentional placeholders. Its admitted declarations are absent from the Solution's axiom dependencies. Runtime receipts are under `checks/runtime/`; the concise machine receipt is `checks/kernel-verification.json`. The PDF was rebuilt and every page inspected. These checks constitute agent review and machine verification; no independent human review or source-author endorsement is claimed.

## Follow-up work

Comparative wall-clock measurements on larger and historical datasets would assess the additional scoring overhead. Caching quartet placements and comparing the exact lower bound against the 2005 conflict bound would test whether their benefits combine. Neither measurement is needed for the proved admissibility, exact tie count or complete unit-cost separation.
