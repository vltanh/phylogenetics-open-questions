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
continuous model-fitting work; the 2016 request itself already has a published network-GOF answer.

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

The implementation includes an exact useful tree-ray relaxation, finite numerical null classes,
and the saturated no-power case. It does not pretend that a finite grid covers a continuous model.
Each candidate used by `finite_models` is fully specified before test data or selected independently;
the null is exactly that finite list. For a fitted topology class, a certified global lower bound
is still needed. The generic mathematical theorem alone is not an implemented network optimizer.

## Stopped routes and exact boundaries

| Route | What was established | Why it was narrowed |
| --- | --- | --- |
| A first network goodness-of-fit test | Cai–Ané already provides one. | Credit the published answer. |
| A new general dependence-safe composite test | Universal inference and e-value merging already supply the principles. | Retain an explicit quartet application and certificates. |
| Product over quartet evidence | Perfect dependence yields expected product `1/r` although each factor has mean one. | Average accumulated row evidence. |
| Plug in the locally best fitted network | The fitted-point score is above the infimum. | It cannot certify class rejection. |
| Full-simplex marginal relaxation | If each envelope dominates its numerator, evidence is at most one. | Report no power explicitly, rather than claiming a useful general network test. |
| Exact historical hybridization count | Nonidentifiable CF models and misspecification obstruct that interpretation. | Only a one-sided bound for correctly specified nested CF-model classes is stated. |

## Review and remaining work

The root agent checked prior art and certificate direction. A second agent independently checked
the finite-law argument, iid projection, predictive/count identity, tree-ray maximum including
boundary cases, and nested error event. Its requested positivity/closure, finite-mixture, prespecified
major-category, and alpha assumptions were incorporated. No human endorsement is claimed.

Next: run the pinned Lean build/axiom audit/Comparator; conduct publication-priority and practical
power review; implement genuinely certified continuous CF-image optimization; model gene-tree
error and informative missingness. These are pending, not treated as settled by finite checks.
