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
| Parallel algorithm target | `frohn2025.1`, also the query/time target in `huber2025.2` | An adaptive branch tournament, persistent-cut compression, and an internal-edge ledger give a proposed quadratic reconstruction algorithm. Lean verifies the executable search interface and its explicit `14 n²` accounting. |

## Result directories and exact scope

- [`ane2024.1-root-blob-anomalies`](ane2024.1-root-blob-anomalies/README.md)
  contains the finite-tree and genealogy-family development. Its main theorem
  assumes pair-marginal sampling consistency of concrete genealogy laws;
  positivity is derived from the recursive tree representation. The passage
  from the network multispecies coalescent to those laws is a mathematical
  argument in the manuscript, not a formalized continuous-time process.
- [`frohn2025.1-blob-query-complexity`](frohn2025.1-blob-query-complexity/README.md)
  contains the algorithm and its interface proofs. The geometric instantiation
  on semi-directed networks, centroid existence, and traversal implementation
  are explained in the manuscript; the Lean theorem does not quantify over a
  raw network graph. The same result addresses the companion Huber question,
  so its proof is not duplicated in a second directory.

The READMEs record the actual build and Comparator results. No catalogue row
is marked solved merely because a conditional interface theorem compiled.
The manuscripts, source definitions, and submission metadata expose the
remaining graph/process formalization work. No human peer review, author
endorsement, or Palomar registration is claimed.

Both packages now pass Lean builds, axiom audits, sandboxed Comparator and
independent NanoDa checking. The [submission index](PALOMAR_SUBMISSIONS.md)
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

## Follow-up work

The highest-value next formal steps are to construct a sampling-consistent
genealogy family directly from the network coalescent, and to instantiate the
certified reconstruction interface on a literal semi-directed graph. These
would close the remaining differences between the biological/combinatorial
applications and the machine-checked objects. No new noisy-data accuracy
guarantee or practical sequence-estimation benchmark is claimed here.
