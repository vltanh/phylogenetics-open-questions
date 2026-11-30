# Shrinking-edge consistency of fully fitted quartet ML

This directory addresses **`susko2011.3`** from `questions.tsv`: whether the correct maximum-likelihood topology is recovered with probability tending to one when the middle edge shrinks more slowly than $N^{-1/2}$.

## Result

For every fixed $r\ge2$, consider the symmetric $r$-state model on a quartet. All five edge fidelities are freely estimated over the entire cube $[0,1]^5$, on each of the three topologies. Write the true pendant fidelities as $a,b,c,d<1$, the internal fidelity as $y$, and

\[
\Delta=abcd(1-y^2)>0.
\]

The probability that **any wrong topology has likelihood at least the true parameter point** is bounded by

\[
\frac{256(r/(r-1))^2(r^4-1)}{N\Delta^2}.
\]

This event contains every wrong global ML choice, including ties. Hence global ML succeeds with probability tending to one if $y_N=e^{-t_N}$, $t_N\to0$, $Nt_N^2\to\infty$, and the product of true pendant fidelities stays bounded below by a positive constant. The pendants can vary with sample size and may approach fidelity one. No uniform minimum pattern-probability assumption is used.

The proof has a reusable finite-alphabet core: every actual likelihood fit is within squared $L^1$ distance $16\chi^2(\hat p,p)$ of the true law, and the actual iid expectation of that Pearson discrepancy is $(K-1)/N$. It treats fitted nuisance parameters simultaneously. The quartet separation is derived from the hidden-state transition law, not assumed as a condition defining the model.

## Scope and status

This is a resolution for the **symmetric $r$-state quartet class**, with all five edges estimated. General substitution matrices, fitted rate parameters, mixtures and larger trees remain open here. The package gives a sufficient above-root-$N$ condition, not a new necessity theorem or the local limiting distribution at the threshold.

Steel–Székely's accessible 2009 preprint already uses the Pearson expectation and gives a separation bound with exponent four. Our argument gives exponent two and an explicit moving-edge quartet consequence. The literature log distinguishes that prior work, the older binary information lower bound, and later likelihood results. The original Susko article's full text was unavailable; the catalogue question and the accessible Susko–Roger 2012 follow-up establish the scope used here. No exhaustive novelty guarantee is made.

**The Lean draft is source-reviewed and uncompiled.** Its library and Solution contain no proof holes or declared axioms. This is not a claim of successful elaboration, kernel checking, Comparator execution, or external Palomar submission.

## Contents

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact theorem map](docs/theorem-map.md), [verification record](docs/verification.md), [literature and remaining scope](docs/literature.md), and [selection record](docs/selection.md).
- `lean/ShrinkingEdge/`: complete proof-source draft, including the actual model, finite sampling law, and ML-existence argument.
- `lean/palomar/ShrinkingEdge/`: independent Challenge definitions, matching Solution, comparator configuration, and `formalization.yaml`.
- `checks/verify.py`: independent exact rational model and likelihood checks.
- `checks/targets.json`: the 33 designated proof targets.

- [Complete submission archive](submission.zip), containing the full directory except the archive itself.

## Reproduce the checks

From this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py
python3 lean/scripts/check_sources.py
```

These commands do not invoke Lean. The source check verifies copied definitions, exact theorem headers, proof-hole hygiene, comparator target lists and the pinned Mathlib revision. The independent checks cover 725 kernel compositions, 72 quartet laws, 48 wrong-fit separations, 3,669 likelihood comparisons including 1,800 fitted laws with zero coordinates, 36 exact Pearson expectations and 40 datasets fitted by actual likelihood on a finite grid. Grid fitting is a check, not the estimator assumed by the theorem.

For Palomar, the prepared entry points are `ShrinkingEdge.Challenge` and `ShrinkingEdge.Solution`, using the adjacent comparator and metadata. The supplied toolchain is Lean `v4.37.0-rc1`, with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Future compilation and kernel/Comparator review remain separate validation steps.
