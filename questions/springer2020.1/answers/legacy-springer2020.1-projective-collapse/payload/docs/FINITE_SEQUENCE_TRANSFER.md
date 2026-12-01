# Finite-sequence error transfer for branch-collapsed quartet inference

**Question:** `springer2020.1`. **Status: Partial.** This is a quantitative follow-up to the true-genealogy result in `docs/paper.pdf`, not a solution of the fixed-sequence bootstrap/aLRT question. The inequalities below are elementary, exact and model-independent; they are not asserted to be new probability theory. They isolate the missing statistical premise without substituting a fixed-length consistency claim.

## 1. A sharp coupling-to-gap theorem

Fix a binary species tree on `n >= 4` taxa and a fixed edge-length threshold `tau`. For each four-taxon support `Q`, let `Z_Q` be the **oracle** resolution after collapsing edges of the *true full gene tree*, taking values in `{0,1,2,unresolved}`; the correct species resolution is `0`. Write

```
Delta_Q = min_{j=1,2} [P(Z_Q=0) - P(Z_Q=j)] > 0.
```

The claimed full-genealogy theorem in this PR establishes the strict positivity of these margins under its own assumptions, at paper level; its arbitrary-n MSC probability coupling is not fully formalized in Lean.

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

## 4. What would close the source question

To establish fixed-sequence support-threshold consistency under a concrete substitution model, it remains to prove a uniform (or suitably integrated) bound `epsilon_Q < Delta_Q/2` for the actual estimator and support procedure, or prove direct observed-quartet dominance without a coupling. Models such as HKY85, T92, T93, GTR, GTR+Gamma with finite sequence lengths require model-specific analysis; no such bound is asserted here.

The deterministic transfer and Hoeffding calculation can be formalized separately, but **neither this note nor its checker is included among the existing 61 synchronized Lean targets**. This boundary avoids claiming that the full statistical statement has a verified Lean draft. The existing Palomar package remains prepared, not submitted.

## 5. Independent finite arithmetic check

`checks/check_gap_transfer.py` checks 8,960 deterministic four-outcome coupling kernels with rational oracle masses (grid denominator four), exhausts both rival margins, and tests sharpness at several rational error rates. By linearity, the deterministic-kernel check also covers mixtures on that grid. It is a diagnostic, not a substitute for the elementary proof or for estimation-error calibration.
