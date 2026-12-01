# Sharp pathwise error certificates for finite Fréchet means

**Question:** `miller2015.2` · **Status: Claimed** · **Lean: 43 verified targets**

Miller, Owen and Provan asked how to assess the error when their stochastic tree-mean
algorithm stops after a sufficiently stable window. This package gives a deterministic,
computable certificate for the mean of the supplied finite law, valid for every realized
path and every finite stopping rule. It also proves that the certificate is the smallest
universal bound based on its two reported statistics, even for BHV tree space.

The [draft paper](docs/paper.pdf) contains the result and full proofs; its source is
[paper.tex](docs/paper.tex). The [submission guide](SUBMISSION.md) identifies the independent
Palomar statement and proof files and the steps to reproduce verification.

## Result

Let `P` be a finite weighted input law, `b` its exact Fréchet mean, and `S_k` the inductive
mean of a realized path `Y_1,...,Y_k`. Maintain the scalar

\[
C_1=0,\qquad C_k=C_{k-1}+\frac{k-1}{k}d(S_{k-1},Y_k)^2.
\]

For the empirical path law `Q_k`, compute the nonnegative gap

\[
g_k=F_{Q_k}(S_k)-C_k/k.
\]

Construct any explicit coupling from `P` to `Q_k`, and let `w` be its cost or a certified
upper bound on that cost. Then

\[
\boxed{d(S_k,b)\leq\frac{w+\sqrt{w^2+2g_k}}{2}.}
\]

The same bound applies to arbitrary weighted binary aggregation trees, including parallel
merges. Every pair `g,w >= 0` is attained by an actual tripod or line example with a
positive-probability resampling path. The proof combines the accumulated CAT(0) quadratic
lower model, the classical variance inequality, and the quadrilateral inequality to obtain
`2 r^2 <= g + 2 r w`; both quadratic terms are needed for the sharp constant.

An error tolerance `eta` is certified without a square root exactly when

\[
w\leq\eta\quad\text{and}\quad g_k\leq2\eta(\eta-w).
\]

A sparse coupling requires no transport optimizer: keep common mass at each input index
and greedily ship residual surplus to residual deficit. At an inspection, the resulting
method uses at most `2m-1` metric queries for `m` input indices and `O(m)` arithmetic and
storage. Tracking the credit adds constant arithmetic per original update. These are
oracle-operation counts; a complete general BHV metric/geodesic implementation is not
part of this package. Under the original iid finite-input resampling, cited laws of large
numbers imply that the radius tends to zero and every positive tolerance eventually passes.

## Prior work and originality boundary

[Miller–Owen–Provan (2015), Algorithm 2.5 and Remark 2.6](https://doi.org/10.1016/j.aam.2015.04.002)
is the source question. **Fixed-budget PAC guarantees were already answered in the literature:**
[Brunel–Serres (2024), §3.3](https://proceedings.mlr.press/v237/brunel24a/brunel24a.pdf).
Their [later paper, arXiv:2502.14069v3](https://arxiv.org/abs/2502.14069v3) also develops
finite-sample barycenter bounds. The manuscript applies Brunel and Serres’s
bounded-support result at error levels `δ K / (k(k+1))` for all `k ≥ K` to obtain
an anytime confidence bound valid when the original `(N, ε)` window first passes.
For a support radius `C`, it gives the radius

\[
\frac{C}{\sqrt{k}}+2C\sqrt{\frac{\log(k(k+1)/(\delta K))}{k}}.
\]

When `K ≥ 7`, evaluating this expression at `K` gives an upper bound at every
subsequent inspection for planning the initial number of iterations.

The proposed contribution is the sharp, deterministic, two-statistic certificate and its
computable arbitrary-stop implementation. The certificate concerns numerical error to the
**finite-input mean**; it does not supply confidence coverage for an unknown population mean.
It adds an inspection computation to the original window rule, rather than inferring an
error bound from `K,N,epsilon` alone. A bounded primary-literature search found no matching
sharp certificate; it cannot establish exhaustive novelty.

The repository audit covered all 286 pull requests and all 307 remote branch heads available
at the initial audit. No earlier `miller2015.2` question directory was found. Prior work on
`miller2015.1` and `miller2015.6` was excluded. See [selection-audit.md](docs/selection-audit.md)
and [source-audit.md](docs/source-audit.md).

## Implementation and checks

`src/certificates.py` uses exact rational arithmetic and accepts exact rational-valued metric
and geodesic callbacks. It includes a rational star-tree implementation and a runnable sharp
example. The generic accumulator does **not** directly implement interval distance oracles.
The separate tolerance predicate can accept already certified outward upper bounds on the
gap and transport cost for an exact aggregation path. Approximate geodesic errors require
additional analysis.

```sh
python src/certificates.py
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package.py --check
```

The executed exact-arithmetic checks passed 340 exhaustive paths, 600 random weighted paths,
77 positive-gap sharp families, 4 zero-gap sharp families, 160 weighted merge hierarchies,
and 8 invalid-input checks. An independent agent additionally checked 1,500 weighted-star
paths and 12 sharp examples using an independent star transport calculation. These checks
support the implementation and examples; the general theorem rests on the mathematical proof.

## Formalization and review status

The canonical Lean development uses finite weighted objectives, actual finite couplings,
recursive aggregation trees, and explicit tripod distances. It derives the variance inequality
from minimization, and checks the sharp examples' population minima and optimal transport.
Its geometric interface contains the standard CAT(0) convexity and four-point inequalities;
it does not assume the certificate. See [statement-map.md](docs/statement-map.md).

The canonical proof sources and standalone `Solution.lean` contain no `sorry`, `admit`, or new
axiom declarations. The Challenge has intentional theorem placeholders. Source and paper
were independently reviewed. The pinned build, axiom audit and default-kernel Comparator passed all 43 targets. NanoDa replay remains pending. Full details are in [verification.md](docs/verification.md).

The standard BHV/Hadamard realization, existence of the mean, identification of tripod
zero-radius coordinates, and cited probability results remain explicit background. The Python
program and operation counts are source-reviewed, not extracted from Lean. Every numbered
paper result has a corresponding draft proof at precisely this stated boundary.
