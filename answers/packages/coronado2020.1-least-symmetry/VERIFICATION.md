# Verification and paper correspondence

**Claimed result. All 25 independent Lean targets passed the pinned build and local Comparator.**

## Exact checks performed

`python3 checks/verify.py` passed:

- 19,767 independently enumerated rooted unordered binary shapes through 16 leaves, comparing the actual Colless and isomorphic-child symmetry counts to the inventory.
- All 512 full inventories against the first-three-score summaries.
- 2,047 sparse split sets (sizes 2–2,048) against direct scalar optimality.
- Eight dyadic-ray instances through 6,144 leaves; exact inventory counts confirm three optimizers where the full inventory was computed.
- A concrete failure of the two-representative variant at 192 leaves, returning 117 instead of 116.
- Directly enumerating all shape witnesses from the scalar Colless recurrence gave 11, 67, and 2,279 minimum-Colless shapes at 24, 48, and 96 leaves. Every least-symmetry Newick shape emitted by the optimizer matched the corresponding exhaustive witness set.

The CLI completed a 100,000-leaf run with minimum symmetry 57,856, 299,905 descriptors, and 5,843,942 candidate pairs. It outputs automorphism orders as powers of two, avoiding Python's decimal-conversion limit. Newick emission uses a token stack and a single join; each output token is emitted once.

## Formal model and exact scope

The actual unordered root-pair type is Mathlib `Sym2`. Distinct scores, equal leaf counts, and shape equality are kept separate. `OptimalShape h n` is a structurally recursive encoding of actual admissible rooted shapes of height at most `h`, with a leaf only when `n=1`. `raw_height_budget` independently proves the elementary full-binary bound `height <= leaves-1`.

The **published** Coronado et al. minimum-Colless sequence and admissible-root characterization identify this grammar, at `h >= n-1`, with the entire minimum-Colless shape class. This known graph-to-grammar identification is explicitly cited background rather than a new Lean graph-isomorphism proof. No hypothesis assumes minimum symmetry, a successful compressed answer, or the dyadic formula.

| Paper component | Lean proof declarations |
| --- | --- |
| Equal-child minimum and equality cases | `pair_lower`, `pair_attained`, `pair_at_double_iff`, `pair_at_successor_iff` |
| Three-representative exchange, including identity collisions | `one_child_exchange`, `covers_square`, `covers_product` |
| Actual finite selector and repeated compression | `takeThree_covers`, `covers_trans`, `compressed_square_step` |
| Actual unordered grammar and all-size optimizer | `candidate_coverage`, `compressed_covers`, `compressed_optimum`, `compressed_attainment`, `compressed_card` |
| Removal of the height restriction | `raw_height_budget` plus the credited root characterization |
| Full inventory's new counting kernels | `weighted_square`, `weighted_product`; the global recurrence composes the credited root alternatives |
| All dyadic sizes and complete equality classification | `ray_minimum`, `minimumRayEquiv`, `ray_minimum_count` |
| Actual maximally balanced ray and gap | `balancedRay_symmetry`, `balancedRay_at_48`, `ray_gap` |

The Lean evaluator uses a height budget for structural recursion; the efficient Python implementation memoizes directly by size. They use the same shape grammar, symmetry correction and three-representative rule. The Python code is not extracted Lean code. Sparse split generation and its published complexity bound, classical graph automorphism counting, and arithmetic/bit-operation analysis are explicit background or paper-level components.

## Source and package review

The independent Challenge copies the same definitions and has no proof-library import. Its shared definitions include finite instance construction and ordinary finite minimum selection. The Solution imports the complete proof library. All 25 target statements match literally. The package script excludes derived proof-valued definitions from the independent snapshot and checks for solution admissions.

Pinned Mathlib source was inspected for `Sym2.eq_iff`, `Sym2.eq_swap`, `Sym2.mkEmbedding`, finite symmetric-square construction, `Finset.sym2_insert`, finite-set minimum selection, three-element cardinality, and product monotonicity. The root agent separately reviewed the mathematics and source and requested the structural height type, symbolic large-order output, and linear-time Newick emission; these fixes were applied. The rebuilt PDF was rendered and inspected.

The pinned build and executable axiom audit passed. All 25 Solution targets depend only on `propext`, `Quot.sound`, and `Classical.choice`. Local Comparator accepted the independent Challenge and replayed the Solution through the default Lean kernel. NanoDa was unavailable locally. The proof of the 48-leaf base case uses kernel evaluation of finite ordered presentations, with proved coverage and agreement of symmetry scores and equality with the unordered shapes.
