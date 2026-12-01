# Integrated multilocus likelihood from site-pattern invariants

**Question:** `wascher2021.1` (Wascher–Kubatko, 2021), with a quantitative advance on `wascher2021.4`.

This research draft gives a noncompact, finite-sample proof of **species-tree topology consistency for the actual integrated multilocus likelihood**. It applies at every admissible true parameter of the clocked coalescent mixture model specified below, and generically in further published model classes. A locus is a whole finite alignment generated conditional on a shared latent genealogy. Different loci are independent; lengths may differ.

The manuscript is [docs/paper.tex](docs/paper.tex), with [the rendered paper](docs/paper.pdf). The pinned Lean build, kernel axiom audit, and default-kernel Comparator run passed for all 30 targets. The local Comparator run used a scratch configuration with NanoDa disabled because the NanoDa executable was unavailable.

## Result

Let `K` be the number of whole-site patterns (`K = κ^n` for `n` taxa and `κ` states), and let `N_l` independent loci have length `l`. Suppose every incorrect candidate's one-site distribution is separated from the truth by an `L1` margin at least `δ > 0`. Then the probability that **any incorrect parameter** comes within `e` log-likelihood units of the true parameter is at most

\[
\prod_l (N_l+1)^{K^l}\exp(-N\delta^2/8+e/2),\qquad N=\sum_lN_l.
\]

The candidate parameter space can be infinite and noncompact. Candidate probabilities may be zero. The result does not require an attained likelihood maximum, limiting length proportions, or bounded log-likelihood ratios. It also bounds errors of an optimizer within `e` of the global supremum, since the truth is an available candidate.

For a fixed finite set of allowed lengths, put `D = Σ_l K^l`. Exact ML has the explicit bound

\[
P(\text{wrong topology})\le C_1e^{-C_2N},\quad
C_2=\delta^2/16,\quad C_1=D!C_2^{-D}e^{C_2}.
\]

These constants establish a rate; they can be too conservative for practical sample-size planning. The full finite bound also supports growing length histograms whenever the log type-count and optimization tolerance are `o(N)` at a fixed positive margin.

## How the phylogenetic gap is supplied

Separation is **proved from universal invariants**, rather than inferred from generic identifiability alone:

- A symmetry equation `Q(S)=Q(T)` for every incorrect candidate gives `||P−Q||₁ ≥ |P(S)−P(T)|`. This yields the rooted-tree route under the published UE model hypotheses.
- A singular `m×m` matrix of candidate marginal event probabilities, whose true determinant is nonzero, gives `||P−Q||₁ ≥ |det M(P)|/(m·m!)`. This yields the unrooted quartet-rank route.
- Two `m×m` event matrices equal at every candidate give `||P−Q||₁ ≥ |det M(P)−det N(P)|/(m·m!)`. Published strict pair-determinant inequalities make this margin positive throughout the clocked mixture model.
- With finitely many wrong topology labels, the minimum of the positive witness margins is positive. The candidate equations hold at nongeneric and boundary parameters too; their zero sets contain the corresponding limits.

[Allman–Long–Rhodes (2019)](https://doi.org/10.1137/18M1194134), Theorem 1 and its proof, supply strict pair-determinant inequalities at **every admissible parameter**, with no exceptional set. The manuscript specifies their ultrametric MSC model: positive internal lengths; common population functions with positive bounded values and locally integrable reciprocals; finite GTR mixtures with positive stationary vectors; class-specific clock rate functions shared by contemporaneous populations; and at least one positive-weight nonconstant class. The new equal-matrix determinant certificate transfers that published separation to integrated likelihood, even against a broader correctly specified UE candidate family. A direct common-coalescence-rate JC calculation supplies an explicit equality-event margin.

[Allman–Long–Rhodes (2024)](https://doi.org/10.1137/23M1558872), Theorems 3.1–3.4, give further generic rooted and unrooted applications. The coalescent process, published strict determinant inequalities, UE membership, and analytic genericity are credited background outside this formalization; the integration and likelihood-transfer steps are explicit source proofs.

## What is new in this package

The candidate family is reduced to one witness per empirical data type, rather than discretizing its parameter space. A square-root likelihood-ratio argument controls each type. The proof then derives the exact first-site marginal **after** integration over the shared genealogy, and converts invariant certificates into the uniform gap. The complete draft includes these bridges; it does not replace full likelihood by a product of one-site likelihoods.

Classical affinity inequalities and type counting are explicitly credited. Xu–Yang's earlier consistency discussion and Allman–Long–Rhodes' identifiability results are also credited. A targeted search is recorded in [docs/source-notes.md](docs/source-notes.md); no exhaustive novelty claim is made.

## Verification and package

There are **30 matching Palomar targets**, with independent Challenge definitions copied exactly from the library. Full proof scripts are supplied, with no admitted proofs or custom axioms outside the intentional Challenge holes.

Completed computational checks: **4,109 assertions**, including exact empirical-type likelihood invariance, heterogeneous loci with zero-support laws, an infinite open Bernoulli parameter class with an unattained boundary supremum, continuous beta-mixture integrals, symmetry certificates and determinant bounds. Two JC examples check the cited limit construction; they are not proofs of generic MSC rank. See [checks/results.json](checks/results.json).

```sh
python checks/verify.py
python lean/scripts/package.py --check
python checks/risk_bound.py --alphabet 2 --gap 1 --histogram 1:200
```

The [verification record](docs/verification.md) records the mathematical review, local Lean verification, and companion checks. [SUBMISSION.md](SUBMISSION.md) gives the pinned build and Comparator commands and archive instructions.

## Remaining scope

The standard strict clocked JC multilocus problem is covered without a genericity exception, along with the larger stated clocked mixture model. The unrestricted catalogue question remains **partial**: arbitrary nonclocked rooted MSC models, exceptional points outside the all-parameter model, dependent loci, genealogy-dependent ascertainment, and freely fitted separate nuisance parameters per locus are outside the result. Numerical parameter consistency, ML versus SVDQuartets efficiency, and practical global optimization remain open here.

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed the draft and source audit. Licensed under [Apache-2.0](LICENSE).
