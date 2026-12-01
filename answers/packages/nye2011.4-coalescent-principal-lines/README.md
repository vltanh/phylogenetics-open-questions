# Coalescent sampling laws for principal lines

**Status: Partial. Question: `nye2011.4`. Research and source-review date: 29 November 2026.**

This package gives sampling laws for Nye's principal-line procedure under the rooted three-taxon multispecies coalescent. Its main finding is a discontinuity caused by the original majority-consensus anchor: at a particular resolved species tree, the optimized projected score does not settle to a deterministic value, even with arbitrarily many independent loci. Recentring the projected coordinates gives a consistent score and a bootstrap procedure valid at every fixed nonnegative internode length.

The [paper](docs/paper.pdf), [paper source](docs/paper.tex), [source audit](docs/SOURCES.md), and [formal-scope statement](docs/FORMAL_SCOPE.md) give the proofs, attribution, and exact verification boundaries.

## Main result

Let $T$ be the species internode in coalescent units. Nye's rule retains a split only when its sample frequency exceeds one half, then assigns its mean length conditional on occurrence. The optimized parallel score is

$$
\widehat V_n=\frac1n\max_{L\ni x_0}\sum_i d(\pi_LX_i,x_0)^2.
$$

At the previously known majority-consensus threshold $T_c=\log(4/3)$, this statistic satisfies

$$
\widehat V_n\Rightarrow\tfrac12\delta_{V_0}+\tfrac12\delta_{V_1},
\qquad
V_0=T_c^2+\tfrac32,
\qquad
V_1=V_0+T_c+\tfrac14.
$$

Numerically, $T_c\approx0.2876820725$, $V_0\approx1.5827609748$, and $V_1\approx2.1204430473$. The separation is approximately $0.5376820725$. The score has almost-sure lower and upper limits $V_0$ and $V_1$, respectively. The paper proves these statements for the exact anchor and objective in [Nye (2011)](https://arxiv.org/pdf/1202.5132), rather than attributing the discontinuity merely to ambiguous choice between equally good lines.

## Sampling theory and repair

- **Resolved species trees:** for each fixed $T>0$, the two lines containing the concordant ray are the population optima. The optimized internal residual has a Gaussian-minus-folded-Gaussian limit. Away from $T_c$, the native parallel score has a Gaussian-plus-folded-Gaussian limit, including the effect of estimating its anchor.
- **The transition:** along $T_n=T_c+h/\sqrt n$, the unscaled score has the same two limiting values with weights $1-\Phi(h)$ and $\Phi(h)$.
- **Ordinary bootstrap:** its conditional probability of selecting one concordant line converges in distribution to Uniform$(0,1)$, although the actual selection probability tends to one half. This statement applies to the native parallel procedure away from $T_c$, and to internal residual fitting for all $T>0$.
- **Recentred score:** centering each line's scalar projections at their empirical mean removes the random-anchor effect. Its population value is $W(T)=2-2e^{-T}/3$, including $W(T_c)=3/2$. The paper gives its sampling law and a symmetry-preserving bootstrap.
- **The star and an adaptive procedure:** at $T=0$, three lines tie and a three-way Gaussian optimization replaces the two-way folded limit. Resampling with all ray labels symmetrized handles this case. Comparing the empirical second-moment spread with $n^{-1/4}$ selects the appropriate symmetry and yields pointwise bootstrap validity for the recentred score at every fixed $T\ge0$. Uniform validity under shrinking alternatives near the star is not claimed.

Bootstrap scores must be centered at the functional of the symmetrized empirical law. Using the original fitted optimum as that centering value generally gives a different limit. The reference code exposes both the fitted law and its exact score.

## Model and remaining scope

There is one lineage per observed taxon, independent loci, accurately observed rooted gene trees, and a common constant population-size time scale. A root marker converts the three rooted topologies to the three quartet splits; ordinary unrooted three-taxon data alone do not have this tripod geometry. Internal radii are strictly positive almost surely under the model. The reference routines require positive radii, since a zero-length BHV point has no uniquely defined ray label.

Pendant lengths may vary in the observations. Every entire principal line keeps its pendant coordinates constant, so they do not change the parallel score. They add a common term to perpendicular residuals; the displayed residual sampling laws concern the **internal residual**.

Larger taxon sets, linked loci, gene-tree reconstruction error, varying population sizes, and general uniform inference across transition regions remain open. The catalogue question therefore retains **Partial** status.

## Reproduce the checks

Run from this question directory:

```bash
python checks/verify.py
python checks/package.py --check
```

The reference implementation in [checks/model.py](checks/model.py) computes exact empirical scores for rational radii, returns all optimal pairs, constructs the symmetry-preserving and specified-critical-null resampling laws, and supplies floating-point population and Gaussian-limit parameters. The tests cover:

| Check | Count | Arithmetic |
|---|---:|---|
| Direct metric score comparisons | 720 | Exact rational |
| Symmetrized moment cases | 960 | Exact rational |
| Exhaustively enumerated bootstrap laws | 18 | Exact rational |
| Density-moment integrals | 25 | Numerical quadrature |
| Positive-variance parameter cases | 7 | Floating point |
| Adaptive symmetry selector cases | 2 | Exact rational |
| Invalid-radius rejections | 2 | Exact input-contract checks |

These checks support the calculations and implementation. Numerical integration and finite examples do not prove the asymptotic statements.

## Lean and Palomar package

The Lean draft has **66 explicit targets** with complete development proof bodies. Independent Challenge and standalone Solution copies preserve definitions and target signatures. Static checks compare the replay, metadata, and pinned dependencies. The development includes empirical-score identities, threshold and covariance algebra, scalar-CLT/Cramér–Wold interfaces, folded and three-way weak-convergence mappings, two-atom transport, and bootstrap-CDF transport.

**The source has been reviewed but has not been compiled, elaborated, or kernel checked.** The MSC density integration, particular stochastic expansions, conditional bootstrap CLT, recurrence, and adaptive-selector arguments retain the paper or cited bridges listed in [FORMAL_SCOPE.md](docs/FORMAL_SCOPE.md). This is not a fully mechanized MSC or bootstrap development. Comparator, NanoDa, and an executable axiom audit have not been run.

The [submission archive](submission.zip) contains the paper, source, checks, and Palomar project. Its digest is recorded in [ARCHIVE_SHA256](ARCHIVE_SHA256), with file digests in [SHA256SUMS](SHA256SUMS). No external submission has been made.

## Prior work and attribution

The MSC density, majority threshold, concerns about consensus lengths, and general nonsmooth-bootstrap theory are existing results. The deterministic spider optimizer is credited to [repository PR #373](https://github.com/vltanh/phylogenetics-open-questions/pull/373). The proposed contribution is the explicit MSC principal-line sampling theory, the score law propagated through the native consensus transition, and the model-specific resampling repairs. [SOURCES.md](docs/SOURCES.md) records the primary literature and the search limits.

The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6 Astra Pro), with parallel research and independent agent review, prepared the draft, code, and formal sources. No independent human review is asserted. Licensed under [Apache-2.0](LICENSE).
