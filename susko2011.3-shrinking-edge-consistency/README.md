# Maximum-likelihood consistency above the root-N edge scale

**Status: Partial** for catalogue question **`susko2011.3`**.

The completed scope now includes **arbitrary fitted single-class Markov matrices** and a **full-pattern quartet-witness theorem for any fixed number of taxa**. The original 2011 article's full text remains unavailable, and rate mixtures are outside the determinant argument, so the package does not claim the complete catalogue question is settled.

## Strongest result

For an arbitrary general Markov quartet, let $H$ be the joint law of its two internal states, let $\pi,\rho$ be its row and column marginals, and let $A,B,C,D$ be its four pendant stochastic matrices. Define

$$
\delta=\det A\det B\det C\det D\left[(\prod_i\pi_i)(\prod_i\rho_i)-(\det H)^2\right].
$$

If the true pattern law is positive and $\delta\ne0$, the probability that **any wrong general Markov fit has likelihood at least the true point** is at most

$$
\frac{256r^2(r!)^4(r^4-1)}{N\delta^2}.
$$

Fitted root distributions, all substitution matrices, singular boundary fits, and ties are covered. The proof derives all six pair-joint matrices from the actual hidden-state law, uses their determinant invariants, and applies the simultaneous finite-alphabet likelihood bound.

For a full pattern alphabet of size $K$, the same bound holds with $r^4-1$ replaced by $K-1$ whenever each wrong fit has a discordant quartet whose true signal magnitude is at least $\delta$. **The witness may depend on the fitted law, and no union over quartets is used.** The proof compares full likelihoods throughout.

Applying the standard quartet-marginal and CTMC identities gives the following consequence. On any fixed binary $m$-taxon tree under a fixed irreducible reversible rate matrix, assume positive true pendant lengths and bounded total tree length. If the minimum internal length $s_N$ tends to zero and $Ns_N^2\to\infty$, every global ML selection in a single-class Markov fitting family containing truth recovers the whole topology with probability tending to one. Several internal edges may shrink. The fitted rate matrix and frequencies need not be fixed.

The ordinary tree-marginal facts and CTMC construction are explicit background interfaces; the Lean witness theorem states their exact projection consequences as hypotheses. It does not contain a new graph-theoretic or matrix-exponential formalization.

## Sharper symmetric-quartet result

For symmetric $r$-state quartets with true pendant fidelities $a,b,c,d<1$ and internal fidelity $y$, put $\Delta=abcd(1-y^2)>0$. With all five edges fitted over the entire cube, the sharper error bound is

$$
\frac{256(r/(r-1))^2(r^4-1)}{N\Delta^2}.
$$

Thus $y_N=e^{-t_N}$, $t_N\to0$, $Nt_N^2\to\infty$, and a uniformly positive true pendant product suffice. No uniform minimum pattern-probability floor is needed.

## Verification and files

**The Lean proof draft is source-reviewed and uncompiled.** Its implementation and Solution contain no proof holes or new axioms. No elaboration, kernel check, Comparator, NanoDa, or external Palomar submission is claimed.

- [Paper PDF](docs/paper.pdf), [LaTeX source](docs/paper.tex), and [complete submission archive](submission.zip).
- [Theorem correspondence](docs/theorem-map.md), [verification record](docs/verification.md), [literature and remaining scope](docs/literature.md), and [selection record](docs/selection.md).
- `lean/ShrinkingEdge/`: finite likelihood/sampling proofs, symmetric model, general Markov model, determinant separation, and full-pattern witnesses.
- `lean/palomar/ShrinkingEdge/`: independent Challenge definitions, matching Solution, strict comparator, and v0.4 metadata.
- `checks/targets.json`: **53** matching targets.
- `checks/verify.py` and `checks/verify_general.py`: independent exact rational checks.

```sh
python3 checks/verify.py
python3 checks/verify_general.py
python3 lean/scripts/sync_challenge.py
python3 lean/scripts/check_sources.py
```

The sources credit Steel's classical determinant/logDet mechanism, Allman–Rhodes quartet recovery, and Steel–Székely's earlier likelihood bounds and Pearson moment. The new checks include arbitrary root laws, singular fitted matrices, nonuniform stationary frequencies, and actual five-leaf full-pattern marginals. They do not certify Lean elaboration. Dependencies remain pinned to Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Rate mixtures, growing taxon counts, numerical algorithms guaranteed to find global ML, exact local limits at $t_N\asymp N^{-1/2}$, and a sharp necessity theorem remain outside scope.
