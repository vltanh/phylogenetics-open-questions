# Tree-of-blobs research decisions

This investigation selected theoretical questions from `questions.tsv`, checked
their cited sources and relevant later work, and assigned separate agents to
distance characterization, root-trapping anomalies, and quarnet complexity.
Older directly relevant questions were considered first; a route was stopped
when the proposed contribution turned out to be established prior work.

| Priority | Question | Finding and decision |
|---|---|---|
| Initial novelty check | `xu2023.4`: distances that recover a useful blob-tree refinement | The proposed anchor factorization and separable isolation-index certificate already occur in Dress et al. (2010), Lemma 2.1, equation (1), and Lemma 2.2. No new result is claimed. Work moved to the concrete genealogy proof below. |
| First sustained target | `ane2024.1`: Conjecture 6 on root-trapping two-blobs | A general positive-semidefinite quartet kernel on finite binary genealogies yields a two-population matching bound of one third, with an exact finite-sampling correction and a stronger stem-dependent bound. The paper applies it to arbitrary network level and Dirichlet-correlated inheritance. |
| Parallel algorithm target | `frohn2025.1`, also the query/time target in `huber2025.2` | An adaptive branch tournament, persistent-cut compression, and an internal-edge ledger give a proposed quadratic reconstruction algorithm. Lean verifies actual query traces for search, weak expansion and complete reconstruction. A request cap and shared-sample concordance-factor estimator strengthen the practical direction. |
| Older algorithm follow-up | `allman2023.5`: improve B-quartet inference | Under the promise of exact, generic standard-NMSC CFs, the quadratic reconstruction produces a tree from which the complete B table follows in output-optimal O(n⁴) time. This is an alternative for compatible data, not a faster least-closure algorithm for arbitrary noisy tables; the latter remains open. The result belongs to the same reconstruction package. |

## Result directories and exact scope

- [`drafts/ane2024.1-root-blob-anomalies`](../../drafts/ane2024.1-root-blob-anomaly/variants/ane2024.1-root-blob-anomalies/README.md)
  contains the finite-tree and genealogy-family development. Its main theorem
  assumes pair-marginal sampling consistency of concrete genealogy laws;
  positivity is derived from the recursive tree representation. The added process development proves concrete generator restriction, normalized parental routing and finite latent mixtures, exact finite clock-history restriction, and a normalized Poisson mixture at a common capacity. The full network-to-genealogy correspondence remains a mathematical argument: capacity independence, population-indexed DAG execution, root completion and continuous latent integration are not all formalized.
- [`drafts/frohn2025.1-blob-query-complexity`](../../drafts/frohn2025.1-blob-query-complexity/README.md)
  contains the algorithm and its interface proofs. The geometric instantiation
  on semi-directed networks, centroid existence, and construction of valid graph
  expansion plans are explained in the manuscript. Lean verifies traversal of
  explicit plans, but does not quantify over a raw network graph. The same result addresses the companion Huber question,
  so its proof is not duplicated in a second directory.

The READMEs record the actual build and Comparator results. No catalogue row
is marked solved merely because a conditional interface theorem compiled.
The manuscripts, source definitions, and submission metadata expose the
remaining graph/process formalization work. No human peer review, author
endorsement, or Palomar registration is claimed.

The expanded process and statistical packages passed complete Lean builds,
all-declaration axiom audits, sandboxed Comparator and independent NanoDa
checking: fifteen RootBlob and twenty-three BlobQueries statements. The
[successful CI run](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46283163272)
also passed the exact implementation checks and effectful oracle smoke test.
Each README records its exact verification evidence. The [submission index](PALOMAR_SUBMISSIONS.md)
records separate public snapshots, exact commit hashes and the explicit project,
configuration and metadata paths for each package.

## Paused distance route

The established predecessor is A. Dress, K. T. Huber, J. Koolen, V. Moulton,
and A. Spillner, *An algorithm for computing cutpoints in finite metric
spaces*, Journal of Classification 27 (2010), 158–172,
[doi:10.1007/s00357-010-9055-7](https://doi.org/10.1007/s00357-010-9055-7),
[preprint](https://arxiv.org/abs/0910.2317).

Xu and Ané's Definitions 11–12 specify the four-point split set and its
compatibility filter. Their Lemma 17 already establishes preservation of
strict four-point splits. Formalizing that implication alone would not settle
the broader question about useful distance data. The exploratory Lean draft
was therefore excluded from the deliverables. The question remains open in
this investigation.

## Strengthening in the continuation

The reconstruction cost now counts primitive requests in an executable adaptive
program. Search, weak-stem traversal and the full insertion loop compose to the
`14 n²` bound without a supplied per-insertion query charge. An IO interpreter
and a native smoke check compare actual calls with the certified pure trace.

For concordance-factor inference, equality patterns recover both ordinary and
anomalous cuts. A deterministic replay theorem reduces adaptive failure to an
error on the fixed exact reference trace. Hoeffding concentration is derived
from independent bounded observations; the same gene trees may be reused across
all queries. At gap `γ > 0`, the capped estimator has at most `14 n²` requests
on every dataset and failure probability at most `84 n² exp(-M γ²/8)`, counting
both wrong outputs and budget exhaustion. This is a finite-data guarantee for
accurately observed independent gene trees, not a sequence-error model or an
empirical performance benchmark.

The root-blob process route now has explicit ordered merger clocks, deleted
lineages, normalized real parental weights, finite shared-latent routing, and
Poisson clock mixtures. The restriction identity uses the same admissible
capacity on both sides. Independence of that capacity needs a separate thinning
or finite-generator uniqueness argument; building it ad hoc was deferred so the
completed local results and the statistical algorithm could be packaged first.

## Remaining obligations and next choices

For root blobs, construct the full sampling-consistent genealogy family from the
network process. The concrete remaining steps are capacity independence,
population-indexed DAG composition, ancestral-root completion, and extraction of
the labelled unrooted genealogy. Continuous Dirichlet integration is also outside
the finite latent-mixture theorem.

For reconstruction, instantiate the certified protocol on a literal semi-directed
graph, including persistent-cut substitution, centroids, and valid expansion and
update operations. Then build a production empirical-CF pipeline and benchmark
finite-data behavior. The mathematical unknown-margin consistency argument is in
the paper; its asymptotic limit is not a separate Lean theorem.

For `allman2023.5`, the arbitrary-table least B-rule closure problem remains open.
A reduction to the compatible-network case would be invalid; no such reduction
or hardness claim is made.
