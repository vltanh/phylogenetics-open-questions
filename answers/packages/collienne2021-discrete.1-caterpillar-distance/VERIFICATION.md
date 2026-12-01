# Verification record

**Result status: Claimed.** The pinned Lake build passes for `CaterpillarDistance`,
`TimeTreeLimit`, `CompressedDCT`, and `Palomar` under Lean 4.37.0-rc1 and
Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The 303 configured
Solution theorem names use only `propext`, `Quot.sound`, and `Classical.choice`.

Lake Comparator accepted all 303 names against the independently elaborated
Challenge using the default Lean kernel. The local run disabled NanoDa in
a scratch copy because its executable was unavailable. The shipped
configuration retains NanoDa for registry use.

## Mathematical and source review

The responsible agent derived the full height formula, its capped-score potential lower bound, and its four-piece upper path. The coordinating agent independently checked the argument, especially disjoint cherries, crowded/tied heights, the empty two-leaf remainder, the published DCT convexity input, and word-RAM versus bit complexity. It contributed the concrete fine atlas and prefix-clade realization. A separate agent supplied and checked the finite zero-cost tie-gallery argument. The final graph/profile bridge uses both path directions, not only an arithmetic cost identity.

The companion transfer sources were already reviewed during the `.5` package and are included with local compatibility fixes, together with all nine `.2` stable-compression modules. They prove the new metric-limit and compression steps locally. The [source audit](SOURCE_AUDIT.md) matches the three clock events to the published FindPath+ algorithm phase by phase. The discrete source premise is literal unit-move shortestness, restricted using published caterpillar convexity. A generic finite affine interval-subdivision principle remains an explicitly documented geometric foundation.

Selected pinned Mathlib APIs were inspected, including finite minima, finite sums, `Tuple.sort`, `Tuple.monotone_sort`, `Tuple.unique_monotone`, permutation sums, lexicographic descent, finite well-foundedness, and adjacent monotonicity. Section/namespace nesting is checked statically. The Lake build independently checks elaboration.

## Independent finite graph checks

`checks/verify.py` enumerates actual caterpillar orders, identifying the unordered bottom cherry, and all strictly increasing integer clock vectors under a fixed ceiling. It adds only valid unit time changes and ordinary adjacent-time NNI moves. Breadth-first search supplies the reference distances without using FindPath or the candidate formula.

| Leaves | Maximum time | Vertices | Undirected edges | All unordered pairs including equality |
| --- | --- | --- | --- | --- |
| 2 | 6 | 6 | 5 | 21 |
| 3 | 5 | 30 | 48 | 465 |
| 4 | 5 | 120 | 252 | 7,260 |
| 5 | 5 | 300 | 720 | 45,150 |
| **Total** | | | | **52,896** |

All formula values matched BFS. The coordinating agent reran the complete checker independently.

## Additional targeted checks

- **2,956 ranked permutations:** stable-tie inversion reduction and record scan matched the direct published strict parent-rank set definitions and an independent general-tree distance engine.
- **920 random general-engine comparisons:** arbitrary endpoint orders and strict times for 2–24 leaves, including disjoint cherries, matched the separate compressed general DCT engine. Symmetry was checked.
- **Four-piece exact costs:** every intermediate pair shared at least two minimum carriers; summed chart cost equalled the formula, also for weak rational profiles.
- **Very large times:** dedicated cases used 100-digit integers, so correctness did not depend on small gaps or floating-point arithmetic.
- **Deep input:** a 20,000-leaf raw nested caterpillar was parsed and compared with itself without recursion. Its recorded timing is a smoke-test measurement, not an asymptotic benchmark.
- **Invalid input:** eight malformed, repeated-label, non-caterpillar, nonpositive, or nonincreasing cases were rejected.

The machine-readable results are in [checks/verification.json](checks/verification.json). No optional testing is needed to repeat these same risks before review.

## Submission checks

The source synchronizer verifies identical Challenge/Solution definitions and theorem signatures, complete standalone replay, balanced namespace/section nesting, and absence of `sorry`, `admit`, or custom axiom declarations in canonical sources and Solution. Challenge placeholders are intentional and counted separately.

Metadata is checked against the bundled official `formalization.yaml` v0.4 schema. Deterministic archive verification checks the ZIP’s exact payload, the file hash manifest, and its SHA-256 digest. Every generated text file has exactly one final newline. The root Lake package name is `CaterpillarDistance` in both configuration and manifest.

The six-page paper is built with LaTeX and visually inspected. All references resolve and there are no overfull boxes. The manuscript retains its claimed research status pending external review.
