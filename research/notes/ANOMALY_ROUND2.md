# Anomaly research: second batch

This batch continues the anomaly work in PR #35 and starts from `main`, with one standalone directory per new question. The catalog lives at the repository root; the former `random-notes/` prefix is no longer present. Layout follows `drafts/fischer2025-perfect.3-fixing-taxon-extremum`.

## Selection and review priority

The 2006 frequency and 2009 sampling questions were the oldest tractable new targets. They ran in parallel with the 2014 ranked-classification problem; the root agent developed the 2013 NNI search question. After the initial reductions, the ranked classification became the first specialist-review priority because it proposes a complete characterization with constructive witnesses.

| Review priority | Question | Main proposed result | Status and remaining scope |
|---|---|---|---|
| 1 | `disanto2014.1` | Complete ancestral-cut criterion; O(n²) classifier; explicit finite-positive witnesses | Full hand theorem proposed; Lean proves the token/hazard/density/perturbation certificates and exact witness. Actual tree/process bridges remain hand proofs. |
| 2 | `joly2009.4` | Complete rooted MDC threshold for sampling `(m,1,1)`, including a two-copy cubic phase and O(m³) evaluator | Partial original answer. Equal/general sampling and the original unrooted-input procedure remain open. Full arbitrary-m process threshold is a hand extension. |
| 3 | `degnan2006.1` | All-size finite-rate Yule anomaly lower bounds, exact certificate histogram, polynomial moment method | Partial original answer. Stopped-Yule convention fixed explicitly; actual full anomaly frequency and broader priors remain open. |
| 4 | `degnan2013.3` | Exact O(mk) NNI lower-tail certificate and a linear-radius search obstruction, even outside anomaly zones | Partial original answer. Complete NNI distribution and average-case guarantees remain open; graph/process bridges are hand proofs. |

The papers, Lean libraries, independent exact checks, practical evaluators, and Palomar files are inside their respective question directories. Each manuscript states its formalization boundary. All Lean proofs are source-reviewed **uncompiled drafts**; no kernel checking, executed axiom audit, Comparator result, human review, or Palomar acceptance is asserted. Intentional proof holes occur only in the independent Challenges.

## Prior-work boundaries

- The 2012 two-population ranked interleaving argument and the 2019 existence of a most probable ranked gene tree sharing the species tree's unranked topology are credited. The proposed new classification tests every ancestral cut. See the ranked package's `LITERATURE.md`.
- The 2020 high-speciation-rate anomaly lower bound is prior art. The frequency package adds quantitative finite-rate control and an all-size calculation, and does not reclaim the high-rate limit.
- Known four-lineage MDC cost formulas are credited in the sampling package. Its broader claim is an arbitrary-sample three-species threshold under unequal sampling.
- A four-taxon anomalous subset cannot be promoted automatically to a full-tree anomaly. The frequency certificate compares full topology probabilities directly.

## Parked routes and next work

An attempted NNI comparison through deep-coalescence cost was stopped after the primary source showed no universal ordering between those distances. Persistent absent splits gave a direct usable certificate instead. The full NNI distribution was left open once a general negative search result was established.

The first formal follow-up should encode the ranked tree-to-cut and MSC path representation: it would close the largest gap between a proposed complete answer and a fully checked theorem. For mathematical throughput, the next sampling target is equal sampling, while the next frequency/search target is a natural branch-length prior with less conservative bounds. Existing STAR, root-blob, and earlier anomaly packages were excluded to avoid duplicating other open PRs.

## Validation record

- Ranked classification: 49 distinct ranked-shape witnesses, 749 admissible-prefix rate checks, and normalization over all 2,700 six-taxon ranked histories.
- Multiple sampling: 150 count-kernel cases, 30 symbolic normalizations, and 36 full labeled-gene-tree laws covering 9,612 topology entries.
- Yule frequency: 850 unordered shapes through 12 taxa, 18 exact MSC instances covering 6,390 topology probabilities, and independent rational-bound checks.
- NNI search: 25 branch-kernel cases, 168 literal marker witnesses, 1,068 unrooted tree states with 8,256 directed NNI edges, full five-taxon MSC comparisons, and 2,520 exact coefficient/PGF checks.

Parallel agents cross-reviewed the principal mathematical arguments. Definition/statement parity, metadata schemas, admission scans, and PDF layout were checked separately. Python evidence supports reproducibility; it is not represented as a substitute for Lean kernel verification.
