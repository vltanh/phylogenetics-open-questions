# Selection, prior work, and retained scope

## Repository audit — November 29, 2026

Initial audit inspected `main` at `0960bcc7ac47dc7e28b8be676aaefecac5665507`, all 308 remote
refs then present, directory names, named commits, and all-state PR searches. The final root-agent
refresh checked **323 remote refs** and the text of all distinct relevant blobs. There was no
pre-existing original result directory for `snaq.8`. Its existing appearances were literature
screens in the `snaq.7` notes, including their Palomar-layout snapshot. The `kolbow2026`
screens concern the other selected question IDs, not `snaq.8`.

Previously approached questions `snaq.7` and `yang2014-quartetbased.3` were excluded. Candidate
`yang2014-quartetbased.2` was set aside because the basic softwired-parsimony/ancestral-labeling
algorithm is already substantially covered by the 2015 FPT, 2022 treewidth, and 2025/2026 labeling
polytope literature, and the repository has related parsimony packages. No new directory for it
was created in this task.

The exact selection criterion was an untouched original question with a concrete, independently
checkable useful extension. A literature-resolution note alone was not represented as a new
solution. `snaq.8` is marked **Partial** for the finite-sample extension and pending practical
general coupled model-fitting work; the 2016 request itself already has a published network-GOF answer.

## Continuation audit — November 30, 2026

The fresh root audit covered **402 remote refs**. The only `snaq.8` result directory is this
package, published as [PR #308](https://github.com/vltanh/phylogenetics-open-questions/pull/308).
The continuation strengthens that existing question/PR rather than opening a duplicate directory.
A cross-ref text search of Markdown, LaTeX, Lean and Python for four-cycle/quartet combinations
with `pooling`, `wedge`, or `continuous ... profil` completed without errors: 13 distinct matching
lines concerned other rate-calibration, sequence, affiliation-motif, or pooling models. It found
no existing NMSC four-cycle likelihood-wedge optimizer. This supplements, rather than replaces,
the targeted prior-package and primary-literature comparisons.

Two especially relevant existing packages were read and compared:

- `frohn2026.1-four-cycle-calibration` concerns the CFN sequence-site model, correlation products,
  classification failures and moment certificates. It explicitly excludes ILS. Its four-cycle
  model is not the NMSC quartet-CF likelihood image profiled here.
- `allman2024.1-stochastic-triangle-coordinates` characterizes the fully sampled internal
  three-cycle's seven-parameter/six-coordinate image and stochastic fibres. Its graph and
  polynomial model differ from the four-taxon four-cycle case here. We do not repackage its
  triangle result or address the adjacent triangle-image questions.

Primary literature already establishes the full fixed-order four-cycle CF wedge: Baños (2019),
the formulas following Theorem 3 and Figures 20/22. The paper explicitly shows the regions filled
by the possible four-cycle orders and the inability of these four-taxon CFs to identify the hybrid
node. Our image/fibre proof is a credited reconstruction. Order-restricted multinomial likelihood
inference is classical (Robertson 1978); Jewell–Kalbfleisch (2004) was also screened for related
pooling methodology, but its multiple-distribution ordering problem is different. No new general
pooling method or new stochastic-image discovery is claimed.

The retained strengthening is a complete **continuous likelihood profile for one specified-order
four-taxon four-cycle**, with exact arithmetic implementation, explicit finite-parameter inverse,
boundary approximation and matching formal supremum proof. It closes this local optimization
subproblem. It does not close shared-parameter optimization over arbitrary multi-quartet networks.

## Sources checked

| Source | Established result and consequence for this package |
| --- | --- |
| [Solís-Lemus–Ané 2016](https://doi.org/10.1371/journal.pgen.1005896) | The source request for network CF goodness of fit. |
| [Cai–Ané 2021](https://doi.org/10.1093/bioinformatics/btaa863) | A published network goodness-of-fit test; quartet outlier aggregation with simulation-based dependence calibration. This answers the broad original request. |
| [QGoF documentation](https://juliaphylo.github.io/QuartetNetworkGoodnessFit.jl/stable/man/gof/) | An existing implementation fits numerical parameters and evaluates the global statistic. It documents normal-approximation limitations and simulation alternatives. |
| [Wasserman–Ramdas–Balakrishnan 2020](https://arxiv.org/abs/1912.11436) | Universal inference, composite null profiling, nuisance parameters, and conservative optimization bounds. These general ideas are prior art. |
| [Nguyen 2020](https://arxiv.org/abs/2009.00848) | Universal inference specifically with marginal/conditional composite likelihoods. Prevents any claim that finite-sample partial-model inference is invented here. |
| [Nguyen–Bagnall-Guerreiro–Jones 2021](https://arxiv.org/abs/2106.14399) | Further explicit composite-likelihood construction and finite-sample guarantees. |
| [Vovk–Wang 2021](https://arxiv.org/abs/1912.06116) | Arithmetic merging of arbitrary dependent e-values is already established. |
| [Baños 2019](https://doi.org/10.1007/s11538-018-0485-4) | Four-cycle CF formulas and the stochastic wedges filled by specified orders; image geometry and four-taxon hybrid-placement ambiguity are prior work. |
| [Robertson 1978](https://doi.org/10.1080/01621459.1978.10480028) | Established likelihood inference for and against multinomial order restrictions. Our explicit three-category pooling formula is a specialization. |
| [Jewell–Kalbfleisch 2004](https://doi.org/10.1093/biostatistics/5.2.291) | Related classical pooling of ordered multinomial parameters across distributions; screened and distinguished from the single-vector wedge. |
| [Repository PR #59](https://github.com/vltanh/phylogenetics-open-questions/pull/59) | Individual cut-quartet tests with predictable betting, e-BH/FWER, and bounded stopping. The full README and manuscript were compared. This package claims none of those inventions. |
| [Repository PR #260](https://github.com/vltanh/phylogenetics-open-questions/pull/260) | `snaq.7` dependence bounds; different question and target, and already approached. |

Primary sources were read through publisher pages, arXiv records, and official package documentation.
The prior-work conclusion is deliberately narrower than a claim of exhaustive publication-priority
clearance. No publication-priority claim is needed for the proved application.

## Retained direction

The concrete extension is a source-reviewed finite-probability treatment of a **shared fitted CF
model**, together with an exact row-envelope scorer and a correct solver certificate direction.
The statistical ingredients, scalar binomial maximizer, and convex-combination arguments are
standard and credited. Their combination is presented as an application/formalization package.

The implementation includes exact tree-ray and complete specified-order four-cycle profiles,
finite numerical null classes, and the saturated no-power case. It does not pretend that a finite
grid covers a continuous model.
Each candidate used by `finite_models` is fully specified before test data or selected independently;
the null is exactly that finite list. For a general coupled fitted topology class, a certified
global lower bound is still needed. The implemented four-cycle optimizer supplies the complete
continuous profile only for its stated local model.

## Stopped routes and exact boundaries

| Route | What was established | Why it was narrowed |
| --- | --- | --- |
| A first network goodness-of-fit test | Cai–Ané already provides one. | Credit the published answer. |
| A new general dependence-safe composite test | Universal inference and e-value merging already supply the principles. | Retain an explicit quartet application and certificates. |
| Product over quartet evidence | Perfect dependence yields expected product `1/r` although each factor has mean one. | Average accumulated row evidence. |
| Plug in the locally best fitted network | The fitted-point score is above the infimum. | It cannot certify class rejection. |
| Full-simplex marginal relaxation | If each envelope dominates its numerator, evidence is at most one. | Report no power explicitly, rather than claiming a useful general network test. |
| Free four-cycle order in each row | The three closed image wedges cover the complete CF simplex. | The useful local test requires a prescribed order; shared constraints are needed for unrestricted-network adequacy. |
| Exact historical hybridization count | Nonidentifiable CF models and misspecification obstruct that interpretation. | Only a one-sided bound for correctly specified nested CF-model classes is stated. |

## Review and remaining work

The root agent checked prior art and certificate direction. A second agent independently checked
the finite-law argument, iid projection, predictive/count identity, tree-ray maximum including
boundary cases, and nested error event. Its requested positivity/closure, finite-mixture, prespecified
major-category, and alpha assumptions were incorporated. No human endorsement is claimed.

The continuation's independent exact checks cover parameter round trips, strict approximations
to boundary points, every pooling region, a separate closed-face candidate enumerator, rational
wedge grids, full-simplex saturation, and exact null rejection sums. The formal proof establishes
an actual least upper bound over all positive finite local parameters, not merely domination on
a numerical grid. Mathematical and source review remain distinct from Lean compilation.

Next: run the pinned Lean build/axiom audit/Comparator; conduct publication-priority and practical
power review; implement certified coupled multi-quartet CF-image optimization; model gene-tree
error and informative missingness. These are pending, not treated as settled by finite checks.
