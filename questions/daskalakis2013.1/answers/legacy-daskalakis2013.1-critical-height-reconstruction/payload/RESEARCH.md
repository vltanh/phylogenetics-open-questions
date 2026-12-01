# Selection and source audit

## Priority

Selected `daskalakis2013.1`, a 2013 question about reconstructing general bounded-edge trees under indels. A polynomial reconstruction theorem for a natural rate class has broader impact than a fixed-topology example. The critical case avoids exponential growth or decay of prefix populations while allowing arbitrary tree height and heterogeneous edge rates.

The repository main tree, the recorded recent PR audit, and the prior indel packages were checked. Existing work on critical **population length-moment identifiability** (`thatte2006.4`, PR #42) concerns a different experiment. The present work uses a single long sequence at each leaf and explicit block statistics. Uniform-cost edit normalization, gaps-as-missing-data likelihood, and prior indel-parsimony reductions were excluded.

## Primary sources inspected

- Daskalakis–Roch, 2013, Section 6 and Lemmas 3.7–3.11: [paper](https://arxiv.org/pdf/1109.5002), [DOI](https://doi.org/10.1214/12-AAP852).
- Ganesh–Zhang, 2019, model and Theorem 2.2, pp. 4–5: [paper](https://arxiv.org/pdf/1811.01121), [DOI](https://doi.org/10.1145/3313276.3316345).
- Andoni–Braverman–Hassidim, length-conditioned `INDEL-REVδ` general-tree result: [paper](https://www.mit.edu/~andoni/papers/phylo.pdf).
- Daskalakis–Mossel–Roch, distorted metrics, Theorem 1 and Corollaries 1–2: [extended abstract](https://faculty.wharton.upenn.edu/wp-content/uploads/2014/07/Phylogenies_without_Branch_Bounds_Contracting_the_Short_Pruning_the_Deep.pdf), [journal DOI](https://doi.org/10.1137/09075576X).
- Mossel, independent older distorted-metric theorem: [preprint](https://arxiv.org/pdf/math/0403508).

The targeted later-source search found no statement of the present unconditioned critical, constant-rate, arbitrary-height polynomial theorem. This is not an exhaustive publication-priority certification. Much of the estimator and the conditional moment method is explicitly credited to the original authors.

## Established mathematical draft

1. Prefix moments on a directed critical indel path remain polynomial in path intensity, even when the tree diameter is linear.
2. A root-prefix availability event handles extinction and short leaf sequences explicitly.
3. Deterministic ancestor intervals sandwich the homologues in each observed block.
4. Conditional block moments yield a uniform **absolute** correlation guarantee; distant pairs cannot spuriously evade the short-distance error test.
5. The existing distorted-distance theorem then reconstructs the unrooted topology.
6. A common stationary eigenfunction extends the proof from binary states to fixed known GTR and related finite-state models.

## Boundaries and parked directions

- Equal insertion/deletion rates are a substantive hypothesis. The unrestricted-rate question is not marked solved.
- Net deletion has a classical collapse obstruction. Without an immortal source, if a common stem of duration `H` has deletion-minus-insertion rate `a>0`, the probability any of `K` initial sites has descendants at its end is at most `K exp(−aH)`. Coupling two different descendant topologies identically above the stem makes all later observations agree on extinction. This gives an exponential root-length barrier at linear height. This is recorded as an illustration of the already-known extinction issue, not claimed as a new separate result.
- A polynomial bound on all accumulated length-scale changes may permit a broader extension, but the empirical normalization and displacement proof have not been completed.
- The polynomial exponents are deliberately loose. Exponential tail bounds could improve them; this was not pursued before securing the complete second-moment proof.
- The continuation constructed actual finite stationary Markov/product marking laws and derived their covariance, fourth moments, zero cross moments and estimator variance. It extended the full risk certificate to history laws with infinite support and history-dependent finite state spaces. The global CTMC-to-observed-state projection, critical prefix moment realization and graph reconstruction bridge remain unfinished. No `sorry` or custom axiom substitutes for them.

## Next concrete gate

Construct the countably supported descriptor law as a pushforward of the critical sequence-valued CTMC, instantiate its convergent prefix/survival moment bounds, and prove the explicit global observed-state projection equality. The finite conditional mean and cross-moment calculation is now complete at source level. Missing prefixes may be padded by their deterministic centers; existing unbounded counts must not be clipped. The finite state-projection route was time-boxed and left at this precise structural interface. Compilation and the published graph bridge remain separate gates.

## Reassessment: quantitative extinction obstruction, then switch

The unrestricted question was reassessed on November 29, 2026. The negative route below is complete mathematically, but its underlying obstruction is already explicit in the literature. Ganesh–Zhang, Section 2.1, p. 4, state that excess deletion creates nearly empty strings and makes reconstruction impossible, crediting Andoni–Braverman–Hassidim. Their final section, p. 18, proposes infinite input strings precisely to remove the depth and length-collapse restrictions. Andoni–Braverman–Hassidim, pp. 4–5, discuss empty leaves and condition their general-tree model on length preservation. The present route is therefore recorded as a quantitative sharpening of a known obstruction, not advertised as a new negative solution.

### Explicit two-tree construction

Fix positive constants `0 < λ < μ`, edge duration `τ`, and any fixed substitution process. For `n ≥ 5`, take a binary comb with `h = n−4` spine edges, each of duration `τ`, and one side leaf at each of its first `h` vertices. Attach one of the two rooted balanced four-leaf trees `((a,b),(c,d))` and `((a,c),(b,d))` at the final spine vertex. All edges, including the six quartet edges, have duration `τ`. The two trees have `n` leaves, different unrooted labelled topologies, bounded edge lengths and height `H+2τ`, where `H = (n−4)τ`.

Let the common root contain `K` sites and put `a = μ−λ`. A single birth family is extinct by time `H` with probability

```
ζ(H) = μ (1 − exp(−aH)) / (μ − λ exp(−aH)).
```

This is the standard birth–death generating function evaluated at zero; it follows directly from Daskalakis–Roch's Equation (2). Couple every root and common-comb event, including the side-leaf branches, identically. If the stem population is empty, all four terminal sequences are empty in the model without an immortal insertion source. Hence the laws `P₀,P₁` of **all observed leaf sequences** obey

```
TV(P₀,P₁) ≤ 1 − ζ(H)^K,
inf_estimator max_i P_i(topology error) ≥ ζ(H)^K / 2.
```

This is a bound against every estimator, including randomized procedures that know all rate parameters and use complete sequences or any statistic of them. For target error `δ < 1/2`, it implies the exact necessary condition

```
K ≥ log(1/(2δ)) / (−log ζ(H)).
```

Since `−log ζ(H) ~ ((μ−λ)/μ) exp(−(μ−λ)H)`, the required root length is at least of order `exp((μ−λ)H) log(1/δ)`. In particular, no polynomial root length gives uniform high-probability reconstruction on these bounded-edge families. The elementary inequality `ζ(H)^K ≥ 1 − K exp(−aH)` also recovers the earlier weaker first-moment bound.

### Robustness to an immortal insertion source

The same obstruction survives immigration, so it does not hinge on the convention for the initial insertion gap. Let `ι ∈ {0,1}` indicate an immortal source inserting at rate `λ`. Independent source immigration contributes the zero-population factor

```
ψ(H)^ι,     ψ(H) = (μ−λ)/(μ−λ exp(−aH)).
```

Indeed its probability of no surviving immigrant family is `exp(−ιλ ∫₀ᴴ(1−ζ(t))dt) = ψ(H)^ι`. Thus the stem is empty with probability `ψ(H)^ι ζ(H)^K`. Conditional on that event, suppressing all source births on the six quartet edges has probability `exp(−6ιλτ)` and makes the two observations identical. Consequently

```
inf_estimator max_i P_i(topology error)
  ≥ (1/2) exp(−6ιλτ) ψ(H)^ι ζ(H)^K
  ≥ c₀ ζ(H)^K,
c₀ = (1/2) exp(−6ιλτ) ((μ−λ)/μ)^ι > 0.
```

For `δ < c₀`, this again requires `K ≥ log(c₀/δ)/(−log ζ(H))`. An immortal source therefore does not restore polynomial-length, uniformly high-probability reconstruction for net-deletion combs.

### Decision

The critical positive theorem remains a useful partial result, with the disclosed formalization gaps above. Adding this already-known extinction mechanism would not settle the remaining noncollapsing regimes or create a novel complete classification. Work on this question is parked; the next investigation is the previously untouched `redelings2005.4` question about probability-preserving TKF2 alignment reversal. No additional conditional certificate is being substituted for a complete solution.
