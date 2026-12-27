# Verification and theorem correspondence

## Mathematical scope

The paper's set-pair definitions and NC1–NC5 clauses are exactly `Defs.lean`; `PairOK` explicitly means exactly one of the four alternatives. The finite taxon type can be relabelled as `Fin n`. Rational weights may vanish and must sum to one. All selection inequalities are strict.

| Paper | Lean | Proof correspondence |
|---|---|---|
| Theorem 1, sufficiency | `consensus_compatible` | Common supporting voters transfer the pair and triple axioms; support monotonicity transfers dependencies. |
| Theorem 1, exact region | `universal_iff` | The same sufficiency and three literal four-taxon witness families. |
| Corollary 2 | `published_lemma_counterexample` | Literal distinct systems, support exactly 3/4, violated NC3. |
| Corollary 2 inputs | `distinctProfile_ok`, `distinctProfile_injective`, `quarters_ok` | Direct finite proofs that all four inputs are different, compatible, and equally weighted. |
| Theorem 3 | `canonical_repairs` | Least stem closure and greatest deletion repair, both proved compatible by the same support bounds. |

The graph interpretation uses the published Theorem 12. The Python program is checked against the finite set-pair model and the literal graph examples. [Published source](https://doi.org/10.7155/jgaa.00633)

## Verification

The pinned Lean build and package-wide standard-axiom audit pass. Comparator accepts the Solution in Lean, NanoDa and verified Con-Ron. The extracted archive passes the build, axiom audit, source synchronization, and the exact executable checks.

The exact checker recomputes the printed graph encodings by reachability and vertex deletion. It checks the rational quota grid, zero weights, strict threshold ties, and the repair extrema against explicit enumeration. [Deterministic results](../checks/results.json)

The mathematical source review maps the local axioms and the independent-quota counterexample to the published result. [Source review](review.md)
