# Research checkpoint: identification by the complete response curve

**Status: unformalized mathematical argument; excluded from the main paper's numbered results and Palomar targets.** This note records a useful route beyond the completed low-scale draft. It has not been translated to Lean or kernel checked. The full symmetric-polynomial bridge is the remaining formalization work.

## Proposed characterization

Fix uniform random ties and `p > 0`. Among finite rival lists with the same total mass `1-p`, the complete response sequence determines the positive rival probabilities up to permutation. Zero-probability rivals cannot be detected. If an upper bound `r` on the number of rivals is known, `B1, B3, ..., B_(r+1)` suffice after zero padding to length `r`.

## Hand proof

For response `B_m`, separate contributions with exactly one target observation from contributions with at least two. When the target occurs once, it can win only when every rival occurs at most once. There are `m-1` distinct observed rivals and a tie among exactly `m` observed categories. Therefore this contribution is

`(m-1)! p e_(m-1)(q)`.

For target count `j >= 2`, each count-vector monomial has rival degree `m-j <= m-2`. Its coefficient depends only on multiplicities and the tie rule, so the sum is a symmetric polynomial in the rival probabilities, of total degree at most `m-2`. By the fundamental theorem of symmetric polynomials, it is a polynomial in `e1,...,e_(m-2)`; the weighted-degree form of the theorem excludes all higher elementary symmetric functions. Hence

`B_m = (m-1)! p e_(m-1) + R_m(p,e1,...,e_(m-2))`.

Since `p` is known from `B1` and `e1=1-p`, recursively invert this triangular system at `m=3,...,r+1` to recover `e2,...,e_r`. The monic polynomial

`t^r - e1 t^(r-1) + e2 t^(r-2) - ... + (-1)^r e_r`

then has precisely the rival probabilities as roots with multiplicity. Equality of the recovered coefficients implies equality of the padded multisets. With unknown finite lengths, compare two lists after padding to their maximum length; equality of all responses gives the same conclusion. Appending zeros leaves each factor of the exact generating function unchanged.

Equivalently, Newton identities give the power-sum leading coefficient

`B_m = (-1)^(m-2) (m-2)! p s_(m-1) + polynomial(p,s1,...,s_(m-2))`.

The paper's `B3` and `B4` identities are the first two nontrivial instances. Symmetric-polynomial and Newton identities are classical tools, not new claims. Pinned Mathlib already contains general results in `Mathlib/RingTheory/MvPolynomial/Symmetric/FundamentalTheorem.lean` and `NewtonIdentities.lean`; proving that this specific response enumeration satisfies their symmetry and weighted-degree hypotheses is still needed.

## What remains before promotion to a formal paper result

1. Represent the capped count-vector law as an `MvPolynomial` and prove invariance under permutations of rival indices.
2. Formalize the target-count decomposition and the degree bound for the `j >= 2` remainder.
3. Connect the response polynomial to the elementary-symmetric generators with the required weighted-degree restriction.
4. Prove recursive inversion and multiset equality, handling zero padding and unknown rival length.
5. Address stability when responses are estimated from finite replicates: division by small `p` and near-multiple roots can make inversion ill-conditioned. Exact identifiability alone does not imply a practical statistical estimator.

This would strengthen the scope from low-scale moments to a broad characterization. It would still not solve unconditional phylogenetic confidence calibration.
