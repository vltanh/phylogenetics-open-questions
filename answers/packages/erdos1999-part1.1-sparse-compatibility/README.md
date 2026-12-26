# Finite sample bounds for maximum compatibility

**Partial answer to `erdos1999-part1.1`.** For iid binary sites, compare the true split set with each of $M$ competitors. Let $g_j,b_j$ be the site masses of splits exclusive to the truth and competitor $j$, respectively. If every $g_j>b_j$ and $1-(\sqrt{g_j}-\sqrt{b_j})^2\le c<1$ with $c>0$, then $k\ge\log(M/\delta)/(-\log c)$ suffices for failure probability at most $\delta$, including ties. A separate count bound uses a variable threshold without a factor for the number of false splits.

The score bound is law-dependent and assumes positive expected gaps against every listed competitor. It applies to binary maximum compatibility by taking the competing internal split sets. The sparse CFN specialization gives an order n log n guarantee uniform over shapes under the specified edge probability bounds. General CFN laws can be inconsistent.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves the finite iid bounds for actual split-set scores, including cancellation of shared categories, optimization at zero competitor mass and the logarithmic sample-size criterion. The variable threshold and second moment use the same finite product law. The CFN application substitutes the published pattern bounds into the sparse-category inequality.

## Score comparison

Take the candidates to be the internal split sets of the other unrooted binary trees. Discard shared splits in each pair. The remaining score increment is positive, negative or zero. Weight the positive increment by `u` and the negative one by `1/u`. At `u=sqrt(b/g)` the resulting product bound has base `1−(sqrt(g)−sqrt(b))²`. For `b=0` the limit gives `1−g`.

The sufficient length can require evaluating every competitor. The strict-frequency certificate avoids that enumeration when it accepts.

## Count threshold

For a good mass floor x, bad mass ceiling y, any integer r ≥ 0 and 0 < u ≤ 1, the probability of some good count at most r or some bad count above r is at most

```text
|G| (1−(1−u)x)^k / u^r + binom(k,r+1) y^r.
```

The first term uses the exact probability generating function of each count. The second sums collision probabilities using total mass at most one.

## Sparse CFN application

For fixed `0 < α ≤ β`, suppose every edge mutation probability lies in
`[α/n, β/n]`. Then `O(n log n)` sites suffice for unique MC recovery uniformly
over all binary `n`-taxon trees. The existing `Ω(n log n)` MC lower bound matches
the order. The result uses Steel's published CFN pattern bounds; those bounds
are credited, not presented as new. General CFN parameters include inconsistent
instances, so an unconditional model-uniform finite upper bound is impossible.

For sparse CFN, take `a = α exp(−4β)`, `b = 16β²`, `x = a/n`, and `y = b/n²`.
Provided `n ≥ max(4, 2β, 12β²/α)`, the choice

```text
ℓ = ceil(3 n log(n) / a),       k = 3ℓ
```

has failure probability at most `3/n² + C(k,3)b²/n⁴ = O(log³ n/n)`.
The constants are conservative; no practical sample-size optimality is claimed.

## An exact certifier that may abstain

Count observed nontrivial binary splits. Select the `n−3` largest counts.
If these splits are compatible and their minimum count strictly exceeds every
excluded count, output their tree and the count gap. Otherwise return
`uncertified`.

Acceptance proves global MC optimality on **every input**, regardless of the
generating model. A competing binary tree must replace equally many selected
splits by strictly less frequent ones. On the sparse-CFN success event, the
selected splits are exactly the true splits. The reference implementation is
in [`src/certify_mc.py`](src/certify_mc.py). Its input is JSON containing equal
length binary sequences; its output is a certificate and Newick tree or an
explicit abstention. Uncertified does not mean that no optimum exists.

```sh
python src/certify_mc.py input.json
python checks/verify.py
```

## Verification

[Draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Theorem map](ALIGNMENT.md) · [Sources](LITERATURE.md)

```sh
python checks/verify.py
python lean/scripts/check_alignment.py
python checks/validate_package.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/SparseCompatibility/comparator.json
```

Apache-2.0. See `LICENSE`.
