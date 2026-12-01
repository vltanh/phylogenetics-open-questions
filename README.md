# Sound Colless-like indices from prime codes and algebraic weights

**Literature and Claimed** for `fischer2023-balance.30`. The 2023 survey asks for additional sound weights. Mir, Rotger and Rosselló had already given transcendental families in the remarks following Propositions 16 and 17. This includes πᵈ. Our draft gives two different families, an exact integer comparison algorithm and an obstruction for rational powers of exponential bases. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Survey, Chapter 16, pp. 173, 175](https://doi.org/10.1007/978-3-031-39800-1_16) · [Mir et al. (2018)](https://doi.org/10.1371/journal.pone.0203401)

For rooted unordered multifurcating trees without unary vertices and every dissimilarity as defined by Mir et al., both weight choices give zero exactly at fully symmetric trees.

| Weights | Result |
| --- | --- |
| The logarithm of the dth prime at internal degree d, zero at leaves | Exponentiating the subtree size gives an integer of at most 2n−1 bits on n leaves. Integer comparison determines order, equality and whether the whole index vanishes. |
| p raised to the power 1/mᵈ for any prime p and integer m ≥ 2 | All weights are algebraic and lie between 1 and p. Irreducibility of the successive radical polynomials separates every pair of symmetric shapes. |

Both satisfy the growth hypothesis of Mir et al., Theorem 18, so the binary comb uniquely maximizes each of their three standard dissimilarity-based indices. A reciprocal-sum condition on internal degrees forces equal-leaf size collisions. In particular every exponential base r > 0 such that a positive power of r is rational fails soundness. The full classification of remaining algebraic exponential bases is open.

The broader question `mir2018.1` asks which functions work in general. The paper gives an exact description by exceptional hyperplanes and explicit new positive and negative families. Deciding membership for a general weight without a leaf cutoff remains open. The natural-valued obstruction from `mir2018.2` / `fischer2023-balance.31` and the locality result `fischer2023-balance.28` address different questions. [Prior obstruction](https://github.com/vltanh/phylogenetics-open-questions/pull/29) · [Locality](https://github.com/vltanh/phylogenetics-open-questions/pull/598)

## Exact checks

Run the following from this directory. In the JSON encoding a leaf is an empty list, and an internal vertex is its list of at least two child shapes.

```sh
echo '[[],[[],[]]]' | python3 -B checks/prime_code.py
python3 -B checks/verify.py
python3 -B lean/scripts/sync_challenge_defs.py --check
```

The first command returns the code 9 and a positive index. The checks compared the zero test with recursive unordered symmetry for all 1,171 shapes through nine leaves. They recovered 1,442 distinct symmetric degree words through 128 leaves, checked the earlier three-degree equal-product certificate and constructed finite reciprocal-sum alphabets for six integral powers.

## Formal status

The [definitions](lean/CollessWeights/Defs.lean) and [theorem statements](lean/CollessWeights/Results.lean) treat unordered tree isomorphism, dissimilarities on real tuples, actual index values and both weight families. Structural definitions adapt the catalogue's Apache-licensed `mir2018.2` code. The Palomar package includes [Challenge](lean/palomar/CollessWeights/Challenge.lean), [Solution](lean/palomar/CollessWeights/Solution.lean) and [metadata](lean/palomar/CollessWeights/formalization.yaml).

All 20 comparator targets are drafts. Fifteen implementation proofs contain an explicit `sorry`, including profile recovery, the word criterion, both soundness proofs, bounds, growth, the published comb theorem, the reciprocal-sum collision and the radical-base corollary. The remaining five have uncompiled proof scripts. The Challenge contains 20 conventional placeholders. The paper proofs received an independent review. The three-page PDF built, shared definitions matched, and Palomar metadata, schema and static source checks passed. Lean compilation, kernel replay, Comparator and external registry submission are pending.
