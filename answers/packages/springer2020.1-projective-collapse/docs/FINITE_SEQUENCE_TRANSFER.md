# Finite-sequence transfer after gene-tree collapse

Under the multispecies coalescent, thresholding true full gene-tree edges at any fixed finite length preserves the strict correct-quartet advantage. With Jukes–Cantor sites and the four-point estimator, an explicit sufficient fixed sequence length ensures consistency of exact maximum-quartet inference after collapse by nonparametric bootstrap support at any fixed cutoff below one. The result permits population-specific rates shared by lineages and full-tree anomaly zones.

## 1. A sharp coupling-to-gap theorem

Fix a binary species tree on `n >= 4` taxa and a fixed edge-length threshold `tau`. For each four-taxon support `Q`, let `Z_Q` be the **oracle** resolution after collapsing edges of the *true full gene tree*, taking values in `{0,1,2,unresolved}`; the correct species resolution is `0`. Write

```
Delta_Q = min_{j=1,2} [P(Z_Q=0) - P(Z_Q=j)] > 0.
```

The full-genealogy theorem establishes the strict positivity of these margins under its own assumptions, at paper level; its arbitrary-n MSC probability coupling is not fully formalized in Lean.

Let `Zhat_Q` be the outcome obtained by estimating a gene tree and applying the *same full-tree threshold*. Suppose the two observations can be constructed on one probability space with

```
P(Zhat_Q != Z_Q) <= epsilon_Q.
```

**Proposition (sharp robust gap).** For every alternative `j=1,2`,

```
P(Zhat_Q=0) - P(Zhat_Q=j) >= Delta_Q - 2 epsilon_Q.
```

The constant 2 is sharp, even with only two resolved outcomes: take an oracle that always reports `0`, and change an `epsilon` fraction of observations to `1`; the gap decreases from 1 to `1-2 epsilon`. Therefore the strict quartet signal survives whenever `epsilon_Q < Delta_Q / 2`.

**Proof.** For `f_j(z)=1[z=0]-1[z=j]`, `f_j` takes values in `[-1,1]`; `|f_j(Zhat)-f_j(Z)| <= 2 1[Zhat != Z]`. Take expectations. No independence of different quartet outcomes within a locus is needed.

Equivalently, a total-variation bound of `epsilon_Q` between the two four-outcome marginal laws suffices. This is a *sufficient* condition; it is not a necessary condition for an estimated method to be consistent.

## 2. An explicit locus-count bound

Assume `m` **independent loci**, with identical marginal law for each quartet, and let

```
gamma = min_Q (Delta_Q - 2 epsilon_Q) > 0.
```

For each `Q,j`, the observed score difference per locus

```
Y_{ell,Q,j} = 1[Zhat_{ell,Q}=0] - 1[Zhat_{ell,Q}=j]
```

lies in `[-1,1]` and has mean at least `gamma`. Hoeffding's inequality gives

```
P(sum_{ell=1}^m Y_{ell,Q,j} <= 0) <= exp(-m gamma^2 / 2).
```

A union bound over two competitors on each of the `binom(n,4)` quartet supports yields

```
P(all empirical quartet gaps are strictly positive)
 >= 1 - 2 binom(n,4) exp(-m gamma^2/2).
```

On this event, the true binary species tree uniquely maximizes the **exact** quartet objective among a candidate family containing it. Thus error probability at most `alpha` is guaranteed by

```
m >= (2/gamma^2) log(2 binom(n,4) / alpha).
```

All constants are explicit. The conclusion is about loci, not sites per locus; it uses an exact optimizer, not an arbitrary ASTRAL-style heuristic. If the candidate set is random, its failure to contain the truth must be added separately by a union bound.

## 3. Turning branch-estimation accuracy into a coupling

For a particular locus, consider the full unrooted true gene tree after suppressing the full root. Match the estimated and true internal edges by split *when their full topologies agree*. Let `L_e` and `Lhat_e` be corresponding measured lengths. Fix `eta > 0`. The following three bad events suffice:

- `E_top`: inferred full unrooted topology differs from the true topology.
- `E_len`: some corresponding full internal edge has `|Lhat_e-L_e| > eta`, on `E_top^c`.
- `E_thr`: some true full internal edge has `|L_e-tau| <= eta`.

Outside their union, every edge's threshold decision is identical (for convention `collapse iff length < tau`); hence every induced quartet outcome is identical. Therefore one may take

```
epsilon_Q <= P(E_top) + P(E_len intersect E_top^c) + P(E_thr).
```

This bound can be sharpened to the edges on `Q`'s internal path, but the full-tree version has a simple common error guarantee. A union over `n-3` true internal edges bounds the threshold-band term from edgewise concentration information.

**Important:** without a distributional bound for `E_top`, `E_len` and the mass near the threshold, the right side may be too large. An estimator that is only *pointwise consistent as sequence length grows* supplies no fixed-500- or fixed-1000-site guarantee. Similarly, bootstrap/aLRT values are not generally calibrated edge-length estimators; the threshold decisions need their own coupling analysis. A positive gap can also be arbitrarily small for species branches approaching zero, so no uniform locus-count guarantee follows without separation assumptions.

## 4. Bootstrap support

The bootstrap theorem in [the paper](paper.pdf) compares the estimated tree after collapse to the uncollapsed oracle. It controls all splits simultaneously through the fraction of failed full-tree fits. The height bound controls saturation, and the coalescence-spacing bound controls the risk of a short internal edge. The empirical and resampled match fractions then control quartet decoding.

Lean covers finite carrier invariance, quartet integrals, path identities, strict finite scores, coupling loss for signed margins, the failed-replicate bound and four-point stability. The general process coupling, concentration and consistency assertions use manuscript arguments. The bootstrap result is for conditional iid sites and exact quartet optimization with the specified distance estimator. It does not establish the same guarantee for arbitrary sequence lengths, aLRT support or heuristic searches.

## 5. Independent finite arithmetic check

`checks/check_gap_transfer.py` checks 8,960 deterministic four-outcome coupling kernels with rational oracle masses (grid denominator four), exhausts both rival margins, and tests sharpness at several rational error rates. By linearity, the deterministic-kernel check also covers mixtures on that grid. It is a diagnostic, not a substitute for the elementary proof or for estimation-error calibration.
