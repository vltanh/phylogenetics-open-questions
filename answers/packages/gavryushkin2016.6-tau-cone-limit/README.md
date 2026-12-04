# Partial: cone geodesics tend to probability one in τ-space

Question: **`gavryushkin2016.6`**, Gavryushkin–Drummond (2016), Problem 17.

**Result:** the τ-space limit subquestion is answered by a new claimed theorem. Under the source's uniform measure on equal bounded cubes, the cone-geodesic probability tends to **1** as the number of taxa grows, with failure probability **O(1/n)** for that original sampling law. The full catalogue question remains **Partial**, because BHV space, t-space, exact general finite-size probabilities, and sharp rates remain unresolved here.

For independent uniform ranked labelled topologies and normalized squared interval masses with expectation `1/(n−2)` at every nontrivial rank, the paper proves

\[
1-\mu_n\le \frac{4(n-k)}{(k+1)(n-1)}
+\frac{4(n-k-1)}{(k+2)(n-1)}+\frac{4k-6}{n-2},
\qquad 2\le k,\quad 2k\le n.
\]

If `r ≥ 2` and `n ≥ r²+2`, this yields `μ_n ≥ 1−12/r`. Uniform cube lengths satisfy the moment hypothesis. The result also covers exchangeable dependent lengths, and lengths dependent on topology when the unconditional rank moments remain balanced. The more general theorem only requires vanishing expected peripheral mass.

For the original uniform cube law, a stronger second-moment certificate gives `1−μ_n ≤ 272/[5(n−1)]` for every `n ≥ 6`. Its optimized finite bound is sharper still. This rate is not claimed optimal.

The key new argument confines all compatible cross-pairs to peripheral ranks using four history events. A sharp root-cut refinement bound controls two events; a telescoping first-cherry formula controls the other two. The published Owen–Provan cone criterion converts this into a probability bound.

## Read the result

- [Draft paper (PDF)](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Prior-work search and scope](RESEARCH.md).
- [Exact manuscript-to-Lean map and proof boundary](THEOREMS.md).
- [Verification record](verification/README.md).
- [Palomar submission instructions](SUBMISSION.md).
- [Deterministic submission archive](submission.zip) and [checksum](submission.zip.sha256).

The youngest-time interval is a common Euclidean factor. “Cone” means that the reduced geodesic reaches the origin, equivalently the full geodesic reaches a star tree. There are `n−2` nontrivial coordinates. The paper explains why the source's `μ₃=1` corresponds to conditioning on different topologies, while unconditional independent sampling gives `2/3`. Both conventions have limit one.

## Status and verification

**The Lean draft is source-reviewed and uncompiled.** It has not been elaborated or checked by Lean's kernel; Comparator, NanoDa, and executable axiom audit remain pending. No external Palomar submission has been made. Canonical proofs and the independent Solution replay have no intentional holes or custom axiom declarations; the independent Challenge has 35 intentional target placeholders. Literal source synchronization is checked separately.

The formal project proves the partition-chain certificate, sharp integral inequality, merger-survival recurrence, expectation domination, squared-uniform moments, a finite variance identity, a pointwise Chebyshev certificate and limiting arithmetic. The geometric interpretation uses the cited classical cone criterion. Uniform-history/root-colouring identification and measurable probability-model construction are explained in the manuscript and remain explicit mathematical input at the formal boundary. This is not an end-to-end Lean implementation of the CAT(0) metric or the random genealogy. See THEOREMS.md for the exact distinction.

Exact Python checks enumerate all ordered history pairs through five taxa (32,733 independent cone tests), all set partitions through seven taxa, rational polynomial cases, and the rate inequalities. They support the draft and do not replace its unrestricted proof. Another agent reviewed the mathematical argument and principal Lean source interfaces. Human specialist and priority review remain pending.

## Reproduce non-compilation checks

```sh
python checks/verify.py
python checks/bound.py 1000
python lean/scripts/sync_submission.py --check
python checks/package_check.py
```

Do not describe these checks as Lean compilation. The pinned Lean project, complete independent replay, comparator configuration, axiom audit and v0.4 metadata are prepared for a later validation run. The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Original question

The [catalogue row](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/gavryushkin2016.6.json) asks for cone probabilities, convergence and limiting meaning in BHV space, τ-space and t-space. [Gavryushkin–Drummond](https://doi.org/10.1016/j.jtbi.2016.05.001) already establish the geometric foundations and positive cone volume. Those facts and the classical algorithm are credited, not claimed as new. The repository and literature search found no prior treatment of this τ asymptotic; novelty remains a research claim rather than a certified priority conclusion.
