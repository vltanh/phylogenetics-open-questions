# Rational weights cannot give sound Colless-like indices

**Question:** `mir2018.2`, also recorded as `fischer2023-balance.31`.

**Result:** a Lean proof of Mir–Rotger–Rosselló's 2018 conjecture that no natural-valued weight function gives a sound Colless-like index. The result also excludes every nonnegative rational-valued weight function, with witnesses of maximum outdegree four.

The pinned Lean build and axiom audit passed. The audit of 583 project
declarations found only the standard Lean axioms. The Palomar Comparator
accepted all seven targets with Lean and NanoDa. Independent exact
computations and static statement checks also passed.

## Stronger theorem

Let `f` assign real weights to vertex outdegrees. Suppose there are real numbers `b,c` and a natural-valued function `g`, with `g(0)=0`, such that

\[
f(d)=b(d-1)+c\,g(d),\qquad d\in\{2,3,4\}.
\]

Then there are two nonisomorphic fully symmetric trees `T,U` with the same number of leaves and the same `f`-weighted size. Both have maximum outdegree four. Joining them at a binary root produces a valid tree that is not fully symmetric but has Colless-like index zero **for every dissimilarity**.

The leaf weight `f(0)` and all weights at degrees above four are unrestricted. Taking `b=0,c=1` gives the natural-valued conjecture. Clearing the three denominators shows that rational weights at degrees **2, 3, and 4 alone** suffice to force failure. The affine form also covers many irrational weights. A full characterization of sound real weights remains open here.

## Why the proof works

A fully symmetric tree is encoded by its successive branching degrees. We use words over `{2,3,4}`. The product of the letters is the leaf count, and a first letter `d` changes weighted size by `x ↦ g(d)+d·x`.

A 225-cell exact certificate constructs **110,418,503,325 distinct words** with common product **110,075,314,176**. Lean uses the proved cardinality to index the same recursive code family by `Fin blockCount`. The equivalence avoids expanding the concrete sum type during elaboration. Equal-product words with letters at least two form a prefix code, so concatenating `t` blocks produces `R^t` distinct shapes with `P^t` leaves. Natural weighted sizes are at most `C·P^t`. For the explicit choice `t=P·C+1`, `R^t>C·P^t+1`, and pigeonhole gives two equal-size shapes with equal leaf count.

The identity

\[
\delta_f(T)+b=(f(0)+b)\,|L(T)|+c\,\delta_g(T)
\]

for these fully symmetric trees transfers the collision to the affine weight. Their binary join supplies the actual zero-index counterexample. The general witness bound is very large; no efficient smallest-witness algorithm is claimed.

## Files

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Canonical definitions](lean/CollessObstruction/Defs.lean): finite trees, unordered isomorphism, actual weighted size and Colless-like index.
- [Block family](lean/CollessObstruction/Blocks.lean) and [exact count certificate](lean/CollessObstruction/Counts.lean).
- [Pigeonhole argument](lean/CollessObstruction/Collision.lean), [tree/affine transfer](lean/CollessObstruction/Trees.lean), and [rational corollaries](lean/CollessObstruction/Main.lean).
- [Independent Challenge](lean/palomar/CollessObstruction/Challenge.lean), [Solution](lean/palomar/CollessObstruction/Solution.lean), [Comparator configuration](lean/palomar/CollessObstruction/comparator.json), and [v0.4 metadata](lean/palomar/CollessObstruction/formalization.yaml).
- [Independent exact checks](checks/verify.py).

## Paper-to-Lean correspondence

| Paper | Main declarations |
| --- | --- |
| Theorem 1: affine obstruction | `affine_obstruction`, `affine_not_sound` |
| Corollary 2: natural and rational weights | `natural_not_sound`, `rational_scale_three`, `rational_internal_not_sound`, `rational_not_sound` |
| Lemma 3: faithful words and prefix parsing | `regular_valid`, `regular_degree_four`, `regular_symmetric`, `regular_leaves`, `regular_iso_injective`, `equal_product_prefixes` |
| Lemma 4: finite block surplus | `code_card`, `encode_allowed`, `encode_product`, `encode_injective`, `block_card`, `block_product`, `block_excess` |
| Lemma 5: bounds | `word_weight_bound`, `power_lower_bound`, `more_words_than_values` |
| Lemma 6: equal-leaf collision | `natural_word_collision` |
| Lemma 7: affine cancellation | `affine_word_identity` |

Child positions are a concrete encoding. The formal `Iso` relation permits all bijections of siblings, so the nonisomorphism statement concerns unordered shapes. The original dissimilarity is harmlessly extended by zero on the empty tuple; the index never evaluates that extension at a leaf. The proof uses only vanishing on constant tuples, a weaker condition than the source's full dissimilarity assumptions.

## Checks performed

```sh
python checks/verify.py
cd lean
python scripts/sync_challenge_defs.py --check
python scripts/check_statements.py
```

All 225 certificate cells agree with the independent multinomial sum by number of letters `4`. The checker also enumerates 28 small word families and verifies four explicit zero-index tree witnesses using exact rational arithmetic. The seven Palomar target signatures match exactly. The source check also verifies
that the library and Solution contain no theorem holes, new axioms, or
`native_decide`.

## Reproduce the Lean build and audit

Lean and Mathlib are pinned to `v4.37.0-rc1`, matching the reference package.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge_defs.py --check
python scripts/check_statements.py
lake env lake comparator --config=palomar/CollessObstruction/comparator.json
```

Palomar project path: `mir2018.2-rational-colless-obstruction/lean`. The seven intentional holes occur only in the independent Challenge. The Solution imports the proof library and supplies the corresponding proof terms. No external submission was made.

## Prior work and remaining boundary

[Mir, Rotger and Rosselló (2018)](https://doi.org/10.1371/journal.pone.0203401) define the indices, characterize fully symmetric trees by degree factorizations, prove soundness for exponential/logarithmic weights, and state the natural-valued conjecture. The [2023 tree-balance survey](https://doi.org/10.1007/978-3-031-39800-1) records the conjecture again. These established results are credited; the obstruction and its finite certificate are the proposed contribution here.

Targeted searches on 29 November 2026 found no later resolution, but do not establish exhaustive novelty. The general characterization asked in `mir2018.1` / `fischer2023-balance.30`, sharper witness bounds, and an efficient smallest-witness algorithm remain open in this package. Source-model fidelity and the complete mathematical argument were reviewed by the authoring agent and the coordinating agent. Independent mathematical review is recorded alongside the kernel checks.
