# Prior-work audit and selection

Audit date: 29 November 2026 (America/Chicago). Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository screen

The current session inspected main, branch inventories and all-state PR titles/bodies. The refresh before this selection covered **375 PRs and 408 branches; the final refresh covered 456 PRs and 488 branches**. Searches for the exact ID `yang2000.2` returned no PRs. Semantic searches for likelihood region connectedness/contiguity, path-connected regions, and sample-space topology found no earlier attempt. An unrelated alignment-mask use of “contiguous” was rejected as a false positive. The current main has no Yang question directory.

Existing likelihood projects were screened for overlap, including network component likelihood, sparse insertion likelihood, quartet-score caching and local branch likelihood geometry. These concern different mathematical objects. Before publishing, a final all-state PR search is recorded in `checks/publication_audit.json`.

## Primary source

Yang, *Complexity of the simplest phylogenetic estimation problem*, Proceedings of the Royal Society B 267 (2000), 109–116, [DOI](https://doi.org/10.1098/rspb.2000.0974).

Read the full indexed primary PDF, especially Figure 4/Table 4 and §5(a), pp. 113–115. The author treats the continuous frequency simplex, explicitly setting aside finite-sample discreteness, and records topology ties. The question asks whether the regions remain contiguous with more species or more complex substitution models. The draft keeps these distinctions instead of silently replacing the sample space by a finite alignment graph or assuming a unique MLE.

Primary full-text location inspected: https://citeseerx.ist.psu.edu/document?doi=4da5345626d1ec661d2854f5f99db56299b17b24&repid=rep1&type=pdf . The indexed copy was readable through the search provider; direct author-site and PMC PDF retrieval failed. The PMC/PubMed records independently confirm bibliographic metadata.

## Existing answer to the geometric ingredient

Alexandr and Heaton, *Logarithmic Voronoi cells*, Algebraic Statistics 12 (2021), 75–95, [DOI](https://doi.org/10.2140/astat.2021.12.75), [arXiv](https://arxiv.org/abs/2006.09431).

**Already answered in literature:** individual inverse maximum-likelihood cells are convex. Proposition 4 of the [full primary preprint](https://arxiv.org/html/2006.09431v1) proves this by intersecting affine likelihood halfspaces. Its §§1–3 were directly inspected, including §2's open-simplex convention and explicit boundary/zero-data qualification. Targeted full-text searches found no Yang reference or connected-core theorem. The official publisher record and authors' [MathRepo companion](https://mathrepo.mis.mpg.de/logarithmicVoronoi/nonlinear-Voronoi.html) were also read. Initial unversioned full-text fetches failed, but the versioned HTML succeeded; the final attribution is supported by the actual proof.

The connected-core region theorem is an elementary consequence of that geometry. We present it as a credited application and precise synthesis, not as a new discovery of log-cell convexity or Gibbs' inequality. We found no explicit prior application resolving the corresponding formulation of Yang's question. Publication priority remains qualified.

## Search coverage

Both search engines were used, with queries combining:

- Yang 2000 / exact paper title / contiguous sample-space partition;
- phylogenetic maximum likelihood / decision or winning regions / connected or path-connected;
- Bregman or logarithmic Voronoi cells / connected sites / model selection;
- the exact repository ID, likelihood connectedness, and semantic equivalents.

Related work on multiple branch-length maxima concerns optimization in parameter space, not connected inverse regions in the data simplex. Likelihood-mapping's triangle of normalized scores is also a different space. Neither was treated as a solution to this question.

## Why Partial

The draft settles attained-fit regions for any path-connected distribution core, strict regions for a path-connected exclusive core, and fixed distribution-label fibers under arbitrary MLE selection. It does not classify every possible degenerate-topology labeling or nonidentifiable mixture model, or every infinite-branch compactification. Those choices are not specified in the catalogue wording. A connected model can have a disconnected exclusive core, so omitting this qualification would overclaim.

## Throughput checkpoint

The parallel screen excluded `steel1992.5` after finding later published uniqueness hardness and repository overlap; it excluded `bryant2006.1` after finding an explicit later FPT compatibility algorithm. New work proceeded on `dress2012.4`, `huber2013.2`, and this question, while the existing `delucchi2020.3` PR was strengthened.

The conceptual semilattice-obstruction direction `delucchi2020.4` was parked. Root derived orbit antichains and invariant-profile meet constraints, and an exploratory finite propagation search reached a contradiction on five taxa. That search was not independently replayed, minimized, or formally verified. It is **not a claimed proof or deliverable for that question**. A smaller shape-orbit ordering relaxation remained feasible. The unresolved task is a compact structural argument that replaces the published finite optimization proof, not another unreviewed computation.
