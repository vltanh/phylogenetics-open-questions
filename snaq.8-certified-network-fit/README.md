# Certified goodness of fit for network concordance-factor models

**Question:** `snaq.8` (Solís-Lemus–Ané, 2016). **Status: Partial.**

**Published answer already exists:** Cai and Ané (2021), [DOI](https://doi.org/10.1093/bioinformatics/btaa863),
introduced network-CF goodness-of-fit tests, implemented in
[QuartetNetworkGoodnessFit.jl](https://juliaphylo.github.io/QuartetNetworkGoodnessFit.jl/stable/).
This package supplies a finite-sample application and formal proof draft using established
universal-inference and e-value methods. It does not claim the first network goodness-of-fit test
or a new general composite-likelihood inference theorem.

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Lean draft](lean/NetworkFit/) ·
[Exact scorer](checks/network_fit.py) · [Prior-work audit](RESEARCH.md) · [Submission](SUBMISSION.md)

## Result

For fixed nonnegative row weights summing to one, normalized alternative word masses `A_q`,
and a candidate network parameter `theta`, form

`E_theta = sum_q weight_q * A_q(observed quartet word) / P_theta,q(observed quartet word)`.

Its expectation is one under the candidate model, even when different quartet rows from a gene
tree are arbitrarily dependent. For a **complete null parameter class H**, the infimum
`E_H = inf_{theta in H} E_theta` therefore yields an exact level-alpha rejection rule at `1/alpha`.
Any nonnegative **certified lower bound** on that infimum is equally safe. The score at a fitted
point is an **upper bound** and does not certify rejection of the full parameter class.

The construction uses existing universal inference, composite-likelihood inference, and arithmetic
e-value merging. Its retained contribution is the explicit network-CF certificate interface,
exact tree-ray computation, source-reviewed proof development, and precise scope boundaries.

| Component | What is established |
| --- | --- |
| Whole-locus dependence | Exact finite marginal sums and a direct Markov proof; no covariance estimates or independence between quartet rows. |
| Numerical model fitting | Valid global profile, null-inclusion monotonicity, and the required lower-certificate direction. |
| Computable tree relaxation | For counts `k,l`, maximize `s^k ((1-s)/2)^l` at `max(1/3,k/(k+l))`; take the maximum over the three major categories. |
| Exact numerator | The positive normalized word probability `2*n0!*n1!*n2!/(n+2)!`, proved via a three-category predictive recurrence. |
| Nested sizes | The smallest nonrejected model size is a lower confidence bound under correct specification; this does not identify historical reticulation count from nonidentifiable CFs. |
| Limits | Dependent row products can inflate expectation; independent row envelopes can lose arbitrarily much shared-model information; an envelope dominating every numerator cannot reject. |

The code implements **fixed finite numerical CF tables**, **tree-ray envelopes**, and a **saturated
no-power diagnostic**. It does not optimize continuous network classes, infer CFs from graphs,
or certify that a numerical grid covers a network model. The continuous-profile result is a
theoretical interface for a future certified optimizer.

## Run

```sh
python checks/network_fit.py examples/tree_signal.json
python checks/network_fit.py examples/finite_models.json
python checks/verify.py
python checks/audit_source.py
```

Input uses integer counts and exact rational strings for probabilities. The default tree-ray mode
includes all three major categories. A supplied `major` category, row universe, weights, and finite
candidate list must be fixed before the test loci or selected using independent training loci.
Restricting the null using the same held-out counts is not automatically valid. The test horizon and
alpha must also be fixed in advance; this package makes no optional-stopping claim.

The statistical assumptions are independent identically distributed **whole loci**, correct positive
quartet CFs, and fixed or independently trained sampling. Within-locus quartet dependence is
unrestricted. Missing observations chosen independently of test outcomes can be handled with
different row sample sizes. Informative missingness, systematic gene-tree error, and arbitrary
across-locus dependence require additional models.

## Validation and formal fidelity

Exact rational checks pass for:

- 3,280 ordered words and their predictive/count-mass identities.
- 51,408 tree-ray likelihood bounds, including empty rows and boundary maximizers.
- 8,400 dependent-locus paths and 48 exact type-I checks, 27 with nonzero rejection probability.
- Three deeper nonzero rejection calculations through 60 loci.
- 486 finite composite-model paths, including relaxation inequalities.

All eight numbered paper results have matching Lean source proofs. **28 Palomar targets** have
literally matching library/Challenge/Solution headers, and the Challenge copies the definitions
without importing project proofs. No proof module or Solution contains an admission or custom
axiom. The finite law, fibre marginal, iid whole-locus projection, normalized predictive mass, global
infimum, and tree-ray maximum are represented explicitly.

**Lean compilation was not performed, as requested.** Source checks and mathematical review do
not establish successful elaboration, a kernel proof, or a runtime axiom audit. Comparator, NanoDa,
human review, external submission, and acceptance remain pending. The proof draft was independently
read by another agent. The paper identifies the coalescent interpretation and external optimization
certificates as scientific/implementation interfaces, not formalized graph or process theorems.

## Prior work and next steps

The original network-GOF request is answered by Cai–Ané. Universal and composite-likelihood
inference are credited to Wasserman–Ramdas–Balakrishnan (2020), Nguyen (2020), and
Nguyen–Bagnall-Guerreiro–Jones (2021); arbitrary-dependence arithmetic merging is prior work of
Vovk–Wang (2021). Existing repository [PR #59](https://github.com/vltanh/phylogenetics-open-questions/pull/59)
already supplies sequential tests for individual cut-quartet nulls. This package concerns shared
candidate models and does not claim novelty for dependence-safe quartet testing itself.

Useful remaining work is certified optimization for scientifically constrained network CF images,
power comparisons with QGoF, and observation models for gene-tree error. Saturated marginal
relaxations can have no power, so enlarging the rowwise null is not automatically useful.

The project follows `fischer2025-perfect.3-fixing-taxon-extremum`, with Lean/Mathlib pinned at
`v4.37.0-rc1` and a dependency manifest. All work is in this one question directory. AI-assisted
authorship and review are documented in the metadata. No source author was contacted.
