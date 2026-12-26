# Maximum-likelihood consistency above the root-N edge scale

A partial answer to catalogue question `susko2011.3`. Susko's limiting theorem treats finite $\sqrt{N}t_N$, and his discussion asks about consistency when that product diverges. The bounds here establish the single-class Markov case. Across-site rate mixtures remain open.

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

The Lean witness theorem assumes the projection consequences of quartet restriction and the CTMC determinant identity. The manuscript uses those facts to prove the fixed-taxon application.

## Sharper symmetric-quartet result

For symmetric $r$-state quartets with true pendant fidelities $a,b,c,d<1$ and internal fidelity $y$, put $\Delta=abcd(1-y^2)>0$. With all five edges fitted over the entire cube, the sharper error bound is

$$
\frac{256(r/(r-1))^2(r^4-1)}{N\Delta^2}.
$$

Thus $y_N=e^{-t_N}$, $t_N\to0$, $Nt_N^2\to\infty$, and a uniformly positive true pendant product suffice. No uniform minimum pattern-probability floor is needed.

## Lean

Lean, NanoDa and verified Con-Ron accepted all 53 original targets. The targets cover the finite likelihood and sampling arguments, the symmetric-quartet bounds, the general Markov determinant identities and full-pattern witnesses.

```sh
cd lean
lake build
```

[Paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Palomar metadata](lean/palomar/ShrinkingEdge/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the mathematical arguments and Lean formalization. [Apache-2.0](LICENSE)
