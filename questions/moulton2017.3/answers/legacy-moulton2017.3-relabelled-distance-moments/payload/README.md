# Exact conditional RF moments for phylogenetic networks

**Status: Partial — question `moulton2017.3`.**

This draft gives exact means and variances of the **full multiset Robinson–Foulds distance** under a uniform relative permutation of the leaf labels, conditional on the two input network shapes. It applies to arbitrary finite rooted leaf-labelled DAGs, at every taxon count and level, and counts every repeated vertex-induced cluster.

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Lean](lean/NetworkMoments/) · [Status and research record](STATUS.md)

## Result

Replace a cluster of multiplicity `r` by the distinct features `(cluster, k)` for `0 <= k < r`. A histogram of `(size, k)` gives the expected number `S1` of matching features. A histogram of ordered feature pairs, recording their multiplicity levels and four intersection-cell sizes, gives the second moment `S2`. If `M1` and `M2` are the vertex counts, then

`mean(RF) = M1 + M2 - 2*S1`

`variance(RF) = 4*(S2 - S1^2)`.

The pair histograms are built **separately** in at most `M1² + M2²` feature-pair visits and then joined by matching keys. They can be reused across a whole network collection. The method does not enumerate `n!` label permutations or all `M1²*M2²` combinations of feature pairs.

This uses the source paper's full multiset symmetric difference. With half-RF, halve the mean and divide the variance by four. Deduplicating clusters changes the statistic; a literal three-taxon level-1 example has mean `8/3` and variance `32/9`, whereas deduplication gives `4/3` and `8/9`.

## Run

```sh
python3 checks/rf_moments.py checks/triangle.json
python3 checks/rf_moments.py checks/triangle.json --scale 1/2
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
```

The CLI accepts JSON with a common `taxa` array and a `networks` array. Every network contains an `edges` list of directed endpoint pairs and a `leaves` mapping from sink vertices to taxa. It validates the rooted DAG and computes literal descendant clusters. Two or more networks are accepted; preprocessing is reused for all pairs. All output means and variances are exact fractions.

Cluster computation costs `O((V+E)ceil(n/w))` bitset-word operations. Histogram construction takes `O(M²ceil(n/w))` expected word operations with dictionary accumulation and at most `M²` stored keys; comparison sorting gives a deterministic logarithmic-factor alternative. Rational arithmetic bit cost is separate. All raw moment sums admit the common denominator `n!`; the reduced mean denominator divides `n!`, and the reduced variance denominator divides `(n!)²`. Integer operands have `O(n log(n+1) + log(M1+M2+1))` bits. Python's executable is not formally verified.

## Verification status

- 6,930 exact multiset pairs checked against 50,538 literal taxon permutations.
- 35 literal binary-network pairs, independent DFS cluster extraction and graph-relabel checks.
- A real level-1 duplicate-cluster example, a variance obstruction to using size histograms alone, and malformed-input rejection.
- Thirteen independent Palomar targets with literally copied definitions and matching Solution statements; no admissions or added axioms in the library or Solution.

**Lean is source-reviewed and uncompiled.** No kernel verification, runtime axiom audit, Comparator/NanoDa execution or Palomar acceptance is claimed. The finite permutation law, fibre-bijection count, multiplicity threshold identity, histogram contraction, full moment formulas and literal graph relabelling have proof drafts. The parser, machine cost model and Python equivalence are outside Lean.

## What remains open

The randomization fixes the graph shapes. This does not supply the source paper's requested moment laws for a topology-changing network generator, a uniform distribution on all network topologies, or the trinet metric. It also does not derive an exact tail distribution from the first two moments. See [STATUS.md](STATUS.md) for the original source and the parked earlier MASN questions.

## Palomar

The independent Challenge, matching Solution, Comparator configuration and v0.4 metadata are in [`lean/palomar/NetworkMoments/`](lean/palomar/NetworkMoments/). The project path is `moulton2017.3-relabelled-distance-moments/lean`. See [SUBMISSION.md](SUBMISSION.md). Lean and Mathlib are pinned to `v4.37.0-rc1` using the Fischer reference layout.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex prepared the proofs, implementation and manuscript. Classical finite permutation counting and the second-moment method are background; historical novelty of the network specialization is provisional. No original-author endorsement or human line-by-line review is claimed.

Apache-2.0; see [LICENSE](LICENSE).
