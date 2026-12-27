# How often do random quartet mixtures favor another tree?

In the binary symmetric model, exact quartet mimicry under a joint density on lengths has probability zero even if the weight is chosen afterwards. For the alternating equal mixture with independent uniform $R,S,U$, the strict Euclidean error probability is $1-\log 2$ over all contrasts. For independent rate-two exponential lengths and uniform weight, population Euclidean and likelihood error frequencies have convergent rational enclosures. Both choose a wrong split on a region of probability greater than $1.412\cdot10^{-10}$.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/matsen2007.3.json) · [Companion phase diagram](../matsen2007.2-euclidean-repulsion/README.md)

## Sampling experiments

The generating split is $12\mid34$. On the alternating family the equal-weight classes have fidelities $(R,S,R,S,U)$ and $(S,R,S,R,U)$. Euclidean fitting of the full pattern distribution favors $13\mid24$ exactly for $U>2RS/(R^2+S^2)$. At equality both splits minimize. Here $1-\log 2$ is about 30.7%.

Under independent sampling the explicit simultaneous error event uses a different active pair in each class. Its probability is a lower bound for the full error frequency. Section 4 gives an arbitrary-precision procedure using real quantifier elimination. It excludes ties with the true topology, including shared fitted distributions. The procedure is a mathematical algorithm. The [rational checks](audit.py) compute the explicit regions, the alternating probability bounds, the elimination witness and a Jacobian determinant. They compare Fourier predictions to direct hidden-state sums. Run `python3 -B audit.py` from this directory.

## Proof map

Lean proves the common-root eliminant, full fitted-edge envelope, sorted-target comparison, attainable cubic minimum, threshold integral, joint error inequalities and sound and eventually decisive score brackets. The manuscript gives the model interpretation, changes of variables, probability and likelihood estimates, generic finiteness and uniqueness, and the semialgebraic volume procedure. The rational checks are separate.

[Envelope](lean/RandomCFN/Envelope.lean) uses the geometric mean of each pair of fitted moments. [Minimum](lean/RandomCFN/Minimum.lean) and [Phase](lean/RandomCFN/Phase.lean) apply to the sorted coordinates of Section 2. [Frequency](lean/RandomCFN/Frequency.lean) handles the remaining split, integration and the algebraic certificate. [Window](lean/RandomCFN/Window.lean) bounds the errors and [Brackets](lean/RandomCFN/Brackets.lean) separates strict comparisons from ties.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/RandomCFN/Solution.lean). The [Challenge](lean/palomar/RandomCFN/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `RandomCFNChallenge` | Manuscript or source |
|---|---|
| `lower` | Section 2, fitted-edge lower envelope |
| `projected` | Section 2, fitted-edge lower envelope |
| `swap` | Section 2, fitted-edge lower envelope |
| `sideMin` | Section 2, global minimum |
| `within` | Section 2, global minimum |
| `minimum` | Section 2, global minimum |
| `root` | Section 2, sharp phase comparison |
| `attain` | Section 2, sharp phase comparison |
| `best` | Section 2, sharp phase comparison |
| `wrong` | Section 2, sharp phase comparison |
| `third` | Section 2, strict third split comparison |
| `threshold` | Section 2, unconditional probability |
| `frequency` | Section 2, unconditional probability |
| `zero` | Section 2, unconditional probability |
| `eliminate` | Section 1, common finite root |
| `nonzero` | Section 1, polynomial witness |
| `invariant` | Section 3, joint error certificate |
| `interval` | Section 3, joint error certificate |
| `certificate` | Section 3, joint error certificate |
| `mass` | Section 3, joint error certificate |
| `bracket` | Section 4, strict risk and common predictions |
| `winning` | Section 4, strict risk and common predictions |
| `losing` | Section 4, strict risk and common predictions |
