# Paper–Lean correspondence

**Status: source-reviewed draft, uncompiled.** The library and its 19 public
targets contain no admissions or custom axioms. This is a statement about source
inspection, not an executed dependency/axiom audit or kernel verification.

All exported target headers are self-contained in `lean/ProfileDP/Main.lean`.
They call the genuine proofs in the named modules below. `Defs.lean` contains
only the shared definitions. Palomar's independent Challenge copies those
definitions and replaces only the target proofs with intentional holes.

| Paper statement | Public target(s), prefix `ProfileDP.` | Proof module and argument |
|---|---|---|
| Proposition 1.1: literal max-min score identity | `cert_game` | `Game.lean`/`Extrema.lean`: take finite minima for each leaf character; maximize the negative second-tree cost by choosing a minimizing extension. |
| Proposition 1.1: both orientations equal the absolute distance | `cert_distance` | `Game.lean`: finite maximum of absolute differences equals the larger directed maximum. |
| Lemma 2.1: changing boundary colors affects only incident edges | `cert_sensitivity` | `Game.lean`: edgewise inequality, followed by summation; the opposite inequality follows by exchanging the two colorings. |
| Lemma 2.1: incident-edge budget is bounded by total degree | `cert_budget` | `Game.lean`: charge each touched edge to an endpoint and bound every boundary degree. |
| Lemma 2.1: normalized graph-response range | `cert_graph_bound` | `Game.lean`: reuse an interior minimizer at the other boundary assignment, then subtract the attained global minimum. General degree bound `D` is explicit; binary-tree application uses `D=3`. |
| Theorem 3.1: compression preserves response equivalence | `cert_compression` | `Profiles.lean`: maximize the offset within each normalized profile and prove pointwise domination in one direction and inclusion in the other. Monotone images, unions and sums preserve that relation. |
| Theorem 3.1: finite number of profiles | `cert_cardinality` | `Profiles.lean`: inject retained responses into bounded integer vectors; equal profile plus greatest-offset property forces equal functions. |
| Lemma 3.2(a): introduce a boundary cost | `cert_edge` | `Semantics.lean`: move a fixed summand through a finite minimum and prove both finite-family inclusions. |
| Lemma 3.2(b): reindex coordinates / introduce an unused coordinate | `cert_reindex` | `Semantics.lean`: exact image equality under any boundary projection or reindexing map. |
| Lemma 3.2(c): forget a minimizing variable | `cert_min_forget` | `Semantics.lean`: minimum over the product equals nested minima, preserving the entire response family. |
| Lemma 3.2(d): forget a maximizing variable | `cert_max_forget` | `Semantics.lean`: outer choices form a Cartesian product; the resulting response family is a union, not a pointwise maximum. |
| Lemma 3.2(e): join independent subproblems | `cert_join` | `Semantics.lean`: independent interior minimizers attain the sum of the two minima; outer choices are paired. |
| Theorem 4.1: global compressed-program correctness | `cert_evaluator` | `Program.lean`: structural induction over every program constructor, including both boundary permutations. |
| Theorem 4.1: optimum preserved | `cert_optimum` | `Program.lean`/`Profiles.lean`: equivalent response families have the same attained maximum minimum. |
| Theorem 4.1: retained response attainability | `cert_attainability` | `Program.lean`: a separate structural induction proves subset containment, using the fact that compression deletes responses. |
| Theorem 4.1: empty-boundary value | `cert_root_value` | `Semantics.lean`: root response vectors have one coordinate; their optimum is the literal finite max-min cost. |
| Corollary 4.2, exact record formula (8) | `cert_records` | `Program.lean`: sum the profile cardinality bound over all `q^s` maximizing keys, each profile having `q^r` coordinates. |
| Corollary 4.3: explicit graph-program interface | `cert_graph_program` | `Main.lean`/`Semantics.lean`: from the stated equality between exhaustive root responses and literal graph cost responses, compose program optimum preservation, constant-response semantics, and the parsimony game identity. The hypothesis specifies cost functions, not the desired numerical optimum. |
| Equation (3): scalar parameter bridge | `cert_parameters` | `Game.lean`: from `k ≤ t ≤ K ≤ 3t` and `t ≤ 1120k`, infer `2k ≤ 2K ≤ 6720k`. The provenance of the hypotheses is published literature, not a new theorem asserted by this file. |

## Graph-to-program interface

The formalized `Program q s r` is precisely the response algebra used by a nice
tree decomposition: zero table; boundary cost; introducing/forgetting each
variable kind; separate maximizing/minimizing coordinate permutations; and join.
The proof of `evaluate_correct` does not assume the evaluator is exact.
`Semantics.lean` independently proves the concrete cost-array equations behind
its transitions. `Game.lean` starts from actual finite sets of graph edges and
actual color assignments, not an assumed parsimony-score oracle.

The paper's instantiation on a valid graph decomposition uses the usual
set-domain identification: children have disjoint forgotten vertices, intersections
are exactly their shared bag, cost edges occur once, and running intersection
prevents a forgotten vertex from reappearing. These checks justify the Cartesian
products in the semantic equalities and the literal edge-cost shifts. This
translation is proved in prose in Section 4 and checked operationally by
`elimination_bags` in the reference code. Its vertex-region bookkeeping is **not
a separately kernel-formalized compiler theorem**. Corollary 4.3 and
`cert_graph_program` expose the missing compiler output as an explicit equality
of response families, then genuinely prove the numerical distance conclusion
from that interface. This boundary is stated in the paper, metadata, README,
and PR. The interface does not assume the desired distance formula.

The actual proof also uses standard externally cited facts: the agreement-forest
characterization of TBR; a polynomial 3-approximate upper certificate; the
`d_TBR ≤ 1120 d_MP` and display-treewidth bounds; the `2 d_MP`-state witness; and
an FPT treewidth approximation. No source claims these known theorems as new.

## Deliberate limits

- The mathematical algorithm handles arbitrary input size. No fixed taxon
  bound or finite enumeration is used in its proof.
- `q + treewidth` is the direct new algorithmic parameterization; the unrestricted
  distance parameter follows from the explicitly cited results and scalar bridge.
- Operation-count analysis and refinement of the Python implementation to Lean
  are not kernel-formalized. The executable core accepts and validates concrete
  AF/decomposition certificates, and supplies an exact but potentially expensive
  fallback.
- The implementation's min-fill heuristic does not inherit the theorem's FPT
  width guarantee. A supplied AF need not be a constant-factor approximation.
- No Lean elaboration, compilation, kernel check, Comparator, NanoDa, external
  submission, or human peer review is claimed.
