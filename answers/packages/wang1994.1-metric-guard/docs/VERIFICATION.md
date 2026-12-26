# Original-question scope and executed verification

Review date: December 1, 2026. Catalogue status: **Claimed**, complete for the literal fixed-construction
question. This is our unpublished obstruction to changing only the
score table in the fixed Wang–Jiang construction. It does not give a
metric MAX SNP-hardness reduction using a different construction; the
source’s question about changing its existing score scheme does not ask
for such a different construction.

## Primary source and exact construction

Wang and Jiang, *On the Complexity of Multiple Sequence Alignment*
(1994), [DOI 10.1089/cmb.1994.1.337](https://doi.org/10.1089/cmb.1994.1.337),
Theorem 7 and Table 4, construct a star from a degree-bounded Max Cut
graph. Their concluding remarks on p.347 ask whether the score scheme
can satisfy the triangle inequality, explaining its relevance to the
approximability difference between binary and unbounded-degree trees.
Original published PDF SHA-256: `5273a668275411c1e8b641af613ab786d122afc3269a85504a21f5d5db794809`.

On p.346 the padding family is exactly
`a^i (# *^(k+1) #)^n` for every `0≤i≤5n(k+1)`. Its size is
`5n(k+1)+1`. The other three source families have sizes at most n, 3k
and kn, so the guards form a strict majority when n>0. The formal
`template`, `guards` and `wangLeaves` definitions encode this literal
guard family. Other leaves are universally quantified, and their source
cardinality bound appears explicitly in the zero-cost alternative.

The formal `Score` contains exactly the assumed nonnegativity, symmetry,
triangle inequality and zero blank/blank cost. It allows zero distances
between distinct symbols and positive letter self-scores, hence covers
more tables than genuine metrics. `dist` is the three-transition
minimum alignment recurrence; its attaining alignment, minimum property,
nonnegativity, symmetry and triangle inequality are proved rather than
assumed. The final dichotomy assumes no desired obstruction or optimum.

For genuine metrics, padding has positive cost and matchings force
quadratic target cost against a linear maximum cut. For exceptional
triangular tables, an explicit fresh optimum is available. A polynomial
L-decoder would then solve the bounded-degree source problem exactly.
The latter complexity inference uses fixed rational scores or another
fixed score encoding with polynomial-time comparison of relevant sums.
P≠NP, complexity classes, decoder existence and computation of the
Python program are outside the Lean theorem statements; no such fact is
introduced as an axiom of the formal library.

## Faithfulness and proof route

All original Lean source files, including the 29 public/private
theorem/lemma declarations, definitions, Challenge, Solution, pins and
Comparator configuration, are byte-identical to the immutable PR #533
snapshot. No proof repairs or new hypotheses were required. The proof
route matches the manuscript: compose pair alignments, derive mass and
diagonal lower bounds, pair guards, use the zero-distance majority, and
separate cases on padding/template costs along matchings.

| Manuscript | Original configured targets |
|---|---|
| Theorem 1 | attained, least, symmetric, triangle, nonnegative |
| Theorem 2 | padding_separation, guard_distance, guard_spread, guard_diagonal, template_diagonal |
| Theorem 3 | majority, fresh_length, fresh_optimal |
| Theorem 4 | matching_optimum, guard_majority, table_obstruction |

The actual complexity consequence is deliberately outside this table.

## Executed checks

The original pins are Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Full `lake build` and all 16 exact-target axiom checks pass. Comparator
accepts all 16 unchanged targets using NanoDa, con-ron and the Lean
default kernel. con-ron reports 7,933 accepted declarations. The
enforcing `lean/scripts/Audit.lean`, using `import all`, checks
141 library/Solution declarations including generated helpers and
permits only `propext`, `Classical.choice` and `Quot.sound`.

The companion program reproduces 20,400 guard-bound checks,
11,560 fresh-center comparisons, 4,116 padding-chain distances and
160 source-cardinality checks. These finite tests check examples, not
the unbounded theorem. Static checks compare all 16 target signatures
and shared definitions, exclude proof admissions/custom axioms, validate
the official v0.4 metadata schema and confirm exact dependency pins.
`checks/kernel-verification.json` records actual build/kernel evidence
hashes; `checks/signature-fidelity.json` records source preservation.

## Literature and duplication

[Elias (2006)](https://doi.org/10.1089/cmb.2006.13.1323) proves exact
NP-hardness of star alignment for every metric over binary or larger
alphabets; its original paper was inspected. That establishes exact
intractability rather than the requested metric approximation hardness.
[Nicolas and Rivals (2005)](https://doi.org/10.1016/j.jda.2004.08.015)
and the restricted approximation results already cited in the manuscript
remain credited background. The [Wang–Jiang–Lawler PTAS](https://www.cs.cityu.edu.hk/~lwang/research/alg96.pdf)
explicitly depends on degree-bounded phylogenies. Fresh searches found
no published fixed-guard obstruction or complete metric MAX SNP-hardness
answer. This is bounded screening rather than proof of originality or
of present global openness. The imported question map associates this
exact question only with #533; the canonical/raw packages are provenance
copies of one contribution.

The fixed-construction obstruction is therefore a complete unpublished
claimed answer to the literal source question, not a verified published
literature answer. Theorem 7 itself uses an L-reduction from bounded-degree
Max Cut. Its fixed table depends on the constant degree bound k, not graph
size n, exactly as in the obstruction theorem. For genuine metrics the
positive-padding obstruction is unconditional; for degenerate triangular
tables the standard computable-score and P≠NP qualification is explicit.
External registry acceptance and human peer review have not occurred.
