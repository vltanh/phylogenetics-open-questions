# Certified goodness of fit for network concordance-factor models

**Question:** `snaq.8` (Solís-Lemus–Ané, 2016). **Status: Partial.**

**Scoped result: Claimed complete continuous likelihood profile for a four-taxon
four-cycle with a prescribed cyclic order**, plus the finite-sample certificate interface.
The known CF image and classical pooling principles are credited; Lean remains an uncompiled draft.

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
exact tree-ray and four-cycle computation, source-reviewed proof development, and precise scope boundaries.

| Component | What is established |
| --- | --- |
| Whole-locus dependence | Exact finite marginal sums and a direct Markov proof; no covariance estimates or independence between quartet rows. |
| Numerical model fitting | Valid global profile, null-inclusion monotonicity, and the required lower-certificate direction. |
| Computable tree relaxation | For counts `k,l`, maximize `s^k ((1-s)/2)^l` at `max(1/3,k/(k+l))`; take the maximum over the three major categories. |
| Complete local network profile | A fixed-order four-cycle fills the strict wedge where its nondisplayed quartet has the smallest CF. Three pooling cases give the exact continuous-parameter likelihood supremum, including boundary optima. |
| Parameter recovery | Every positive realization has inheritance `B < gamma < 1-A` and edge exponentials `x=1-A/(1-gamma)`, `y=1-B/gamma`; the midpoint gives a constructive inverse. |
| Exact numerator | The positive normalized word probability `2*n0!*n1!*n2!/(n+2)!`, proved via a three-category predictive recurrence. |
| Nested sizes | The smallest nonrejected model size is a lower confidence bound under correct specification; this does not identify historical reticulation count from nonidentifiable CFs. |
| Limits | Dependent row products can inflate expectation; independent row envelopes can lose arbitrarily much shared-model information; an envelope dominating every numerator cannot reject. |

The code implements **fixed finite numerical CF tables**, **tree-ray envelopes**, the **complete
continuous four-cycle profile with prescribed order**, and a **saturated no-power diagnostic**.
Multiple rows use conservative independent row envelopes and may discard shared network constraints.
The code does not infer CFs from graphs, optimize arbitrary coupled network classes, or certify that
a numerical grid covers a network model.

### Exact four-cycle optimizer

Put the prespecified nondisplayed count first, `a`, and sort the other two counts as `b <= c`.
For `N=a+b+c>0`, the maximizing CF vector in the closed image is:

| Count region | Maximizing vector |
| --- | --- |
| `a <= b` | `(a,b,c)/N` |
| `a > b` and `a+b <= 2c` | `((a+b)/(2N), (a+b)/(2N), c/N)` |
| Otherwise | `(1/3,1/3,1/3)` |

An empty row uses the uniform vector and has likelihood one. A boundary optimizer may require a
limit of positive finite network parameters; explicit interior perturbations prove that its value
is the exact supremum. This completes the local continuous optimization problem. If the cycle order
is instead free independently in every row, the union of the three closed wedges is the full simplex;
the saturated row relaxation has no power under the supplied certificate. Shared multi-quartet
constraints can still be informative.

## Run

```sh
python checks/network_fit.py examples/tree_signal.json
python checks/network_fit.py examples/finite_models.json
python checks/network_fit.py examples/four_cycle_order_signal.json
python checks/verify.py
python checks/verify_cycles.py
python checks/audit_source.py
```

Input uses integer counts and exact rational strings for probabilities. The default tree-ray mode
includes all three major categories. `four_cycles` requires a `nondisplayed` category in every row.
A supplied `major` or `nondisplayed` category, row universe, weights, and finite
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
- 375 four-cycle parameter round trips and 381 strict approximations of boundary points.
- 5,313 four-cycle profiles checked against independent closed-face enumeration and 45,720 exact
  rational-grid comparisons; all four pooling cases, including empty rows, occur.
- 1,771 free-order saturation checks and 24 exact four-cycle type-I calculations, all with nonzero rejection.

All eleven numbered paper results have matching Lean source proofs. **36 Palomar targets** have
literally matching library/Challenge/Solution headers, and the Challenge copies the definitions
without importing project proofs. No proof module or Solution contains an admission or custom
axiom. The finite law, fibre marginal, iid whole-locus projection, normalized predictive mass, global
infimum, tree-ray maximum, four-cycle image/fibre, and exact positive-parameter likelihood supremum
are represented explicitly.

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

Baños (2019), [DOI](https://doi.org/10.1007/s11538-018-0485-4), already describes the four-cycle
image. Order-restricted multinomial inference is classical, including Robertson (1978),
[DOI](https://doi.org/10.1080/01621459.1978.10480028). The contribution is the explicit exact
network-CF specialization, executable profile, and matching proof/certificate package.

Useful remaining work is certified optimization for coupled multi-quartet network CF images,
power comparisons with QGoF, and observation models for gene-tree error. Saturated marginal
relaxations can have no power, so enlarging the rowwise null is not automatically useful.

The project follows `fischer2025-perfect.3-fixing-taxon-extremum`, with Lean/Mathlib pinned at
`v4.37.0-rc1` and a dependency manifest. All work is in this one question directory. AI-assisted
authorship and review are documented in the metadata. No source author was contacted.
