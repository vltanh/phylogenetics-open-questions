# Review and exact scope

## Mathematical audit

The proof covers actual profiles using an explicit prefix decoder. Every expression with `n` leaf occurrences has code length `2n−1`; `read_encode` proves decoding with an arbitrary suffix. The larger family includes repeated labels and invalid words. Its size is exactly `(n+2)^(2n−1)`, and every intended expression profile occurs in it. A small-cover hypothesis is not assumed.

For each candidate word the finite exponential moment is exactly `(a+2)^N`. When `a≥1`, every bad input contributes at least `a^k` to the sum over candidate words. Summing and enlarging to all inputs proves the bad-word bound and the strict existence certificate. This is a finite arithmetic proof, with no assumed concentration theorem.

The asymptotic margin is derived from standard logarithm bounds. The proof then specializes `log(x)/x→0` to `x=n+2`, and establishes `(2n−1)log(n+2)<δ n(n−1)/2` eventually for every positive `δ`. The pair-coordinate cardinality is proved from Mathlib's count of ordered pairs and cast of `n.choose 2`. Finally `Nat.lt_ceil` converts the strict integer threshold to the stated strict real agreement fraction. There is no assumed entropy estimate or asymptotic conclusion.

The family can be sampled in quadratic time, but the package does not claim an efficient certificate for the optimum of an individual sampled input. The large exact certificates prove existence and a failure bound without supplying those inputs.

## Published graph bridge and scope

[Van Iersel, Moulton, de Swart, and Wu (2017)](https://doi.org/10.1007/s11538-017-0275-4), Theorem 3, transfers any compatible thin collection of binary level-1 binets to a binary level-1 network. Their Lemma 4 preserves a level-1 network's entire binet profile while reducing its cycles to triangles. These triangles and tree roots give the paper's two binary operations. To cover an arbitrary-level network, apply Theorem 3 to its subcollection of agreements with the given input, then Lemma 4.

These are cited background DAG results. The Lean development proves the explicit word/expression core; it does not claim a formal DAG transfer theorem. The original paper's Theorem 7 supplies the matching one-third lower guarantee. No result from the unfinished `vaniersel2017.2` counting investigation is used.

The conclusion settles the uniform guaranteed-fraction part of `vaniersel2017.4`. Improved approximation ratios relative to the optimum remain open. In particular, this extremal construction is not an approximation-hardness proof.

## Paper and Palomar fidelity

The twelve Challenge statements and Solution statements have identical headers. Their headers also match the corresponding library declarations. Challenge imports only Mathlib and independently reproduces all shared definitions, including the actual expression inductive type, decoder, and moment margin, byte-for-byte from `Defs.lean`.

The library and Solution contain complete source-level proof drafts without `sorry`, `admit`, or added axioms. The Challenge contains twelve intentional placeholders. `lean/scripts/check_alignment.py` checks these textual properties. `Audit.lean` lists the proposed axiom inspections for a later Lean run.

The real logarithm inequalities, logarithmic limit, ordered-pair cardinality, binomial cast, ceiling conversion, and finite product/sum APIs were checked against the pinned Mathlib source. Cross-agent review found no mathematical gap in the finite count or analytic argument. This does not establish successful elaboration or kernel acceptance.

## Novelty and remaining gates

The finite exponential method, union bound, and prefix coding are standard. The proposed new result is their application to the original thin-input guarantee question. Targeted searches did not locate an earlier statement of that conclusion; this is a provisional assessment, without specialist or independent human review.

Lean compilation, kernel checking, axiom inspection, NanoDa, and Palomar Comparator have not run. The package is prepared for these checks and has not been submitted externally. Independent finite enumeration and integer calculations corroborate the argument; they do not certify every size or the Lean source.
