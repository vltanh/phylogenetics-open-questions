# Statement and proof alignment

All theorem names below are in `BiconvexInput`; each has an identical independent Challenge signature in namespace `BiconvexInputChallenge`. The Solution uses the original theorem. `sync_interfaces.py --check` compares the canonical source signatures, copied definitions, Challenge, Solution and Comparator list exactly.

| Paper | Lean target | Same proof and scope |
| --- | --- | --- |
| Theorem 2.1 | `cover_family` | Literal double-star and inserted edge; paths give connectedness; nested neighborhoods and explicit ranks give chain/biconvex; explicit covers and matchings give exactly 2/3. |
| Theorem 2.2 | `recognition_family` | Literal caterpillar; natural orders give biconvexity; explicit paths give connectedness; three pair-neighborhoods on three columns obstruct every possible interval ordering after insertion. |
| Lemma 3.1 | `transcript_stability` | Structural induction on the actual binary query tree. Both answer and transcript agree. |
| Lemma 3.2 | `deterministic_query_bound` | Every candidate cell must appear; its injective image is a subset of the transcript's finite set; distinct count is at most list length. |
| Theorem 3.3 | `randomized_query_bound` | For each seed, query-hit indicator plus the two error indicators is at least one; weighted finite sums and injective candidate counting give `(1−2ε)|I|`. |
| Corollary 4.1, deterministic cover | `cover_deterministic_bound` | Applies the general bound to `coverOracle`, `coverChanged`, `coverCell`; outputs 2 and 3. |
| Corollary 4.1, deterministic recognition | `recognition_deterministic_bound` | Applies the general bound to `recognitionOracle`, `recognitionChanged`, `recognitionCell`; outputs true and false. |
| Corollary 4.1, randomized cover | `cover_randomized_bound` | Same literal graph oracles and finite weighted error definitions. |
| Corollary 4.1, randomized recognition | `recognition_randomized_bound` | Same literal graph oracles and finite weighted error definitions. |
| Corollary 4.2 | `approximation_gap` | `2ρ<3` separates a ratio-correct baseline cardinality from every feasible inserted-graph cover. |

## Exact boundaries

- `Biconvex` uses injective natural-valued ranks and the between-neighbors condition, equivalent to linear orders on each finite vertex set. Arbitrary gaps in those ranks do not strengthen the predicate.
- `Connected` means a finite walk between every pair of vertices of the actual bipartite graph. It is not a supplied hypothesis for the gadgets.
- `CoverNumber E k` requires both an explicit size-`k` cover and a proof that every cover has at least `k` vertices. The key values are not assumed.
- `QueryTree` may ask arbitrary cells adaptively and may repeat queries. `transcript` counts repeated queries. There is no assumption that the algorithm's queries are fixed in advance.
- `OneChange` only states that a graph family differs from its baseline at its named entry; the literal graph-specific proofs establish it. The indistinguishability conclusion is derived by induction, not an axiom or a hypothesis.
- Randomness is a finite seed set with arbitrary nonnegative real weights summing to one. The formalization does not construct an unbounded random tape or claim an almost-sure-termination extension.
- The factor-`<3/2` lower bound uses the paper's explicit output-cardinality postprocessing of `approximation_gap` and the query theorem. The formal target is the exact cardinality gap; the postprocessing is not a separately implemented approximation algorithm.
- Classical `O(v+e)` algorithms, direct edge-list counts, the all-entry upper bound, and asymptotic notation in the explanatory applications are not new formal algorithm targets. They are distinguished in Section 5 of the paper. There is no claim that the original sequence-matrix preprocessing has been optimized or lower-bounded.

## Verification and catalogue status

All ten original targets pass the pinned full build, NanoDa and the default Lean kernel. The enforcing audit checks all 235 public/private declarations of four library modules and Solution, with only the three standard permitted axioms. All 42 original theorem and lemma statements and Defs.lean bytes are preserved. Challenge alone has ten intentional holes.

The oracle advance is verified. The catalogue contribution is **Partial**: the literal source does not specify its representation, and prior O(v+e) algorithms are not a proof of the original node-linear bound. The original PR remains open. The exact boundaries listed above are unchanged.
