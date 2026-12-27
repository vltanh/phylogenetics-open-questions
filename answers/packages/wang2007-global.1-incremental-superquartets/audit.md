# Source, novelty and scope audit

Audit date: 29 November 2026. Result status: **Partial** for `wang2007-global.1`;
**Claimed** exact oracle/aggregation theorem.

## Source match

- Catalogue: exact family `Maximum likelihood`, hub `gene-tree`, question
  `wang2007-global.1`, year 2007. The source asks to reduce the fifth-order cost,
  especially repeated super-quartet likelihood calculations.
- Primary paper: [DOI](https://doi.org/10.1142/9781860947995_0014),
  [author PDF](https://maths-people.anu.edu.au/brent/pd/rpb228.pdf),
  [conference-hosted PDF](https://www.comp.nus.edu.sg/~wongls/psZ/apbc2007/apbc233a.pdf).
- Preprint pp. 4-5: every four active component trees are scored; three topology
  likelihoods are normalized, pair contributions are aggregated, and confidence is
  `M_ij / C(m-2,2)`. The maximum-confidence pair is merged. Scored stages end at four.
- Preprint p. 8: the repeated score calculations dominate and two heuristic
  reductions are suggested. The exact update here preserves the rule and all scores.
- Quartet-locality is explicit. Exact per-quartet likelihood optimization may
  reoptimize all branch lengths, including those within old components, because the
  underlying topology/data/model optimization problem is unchanged. A globally
  changing model or context-dependent local-optimizer initialization is outside scope.

## Repository exclusion check

The clean base was `0960bcc` (full revision recorded in `selection-audit.md`). No
directory/history path matched `wang2007*`; no manuscript/README occurrence of the
question or super-quartet result was found. All-state PR searches for `wang2007` and
`"super-quartet"` returned no matches before work began. The parent-agent audit
also checked category-wide prior PRs and branches; see [selection-audit.md](selection-audit.md).

`holder2011.2` was explicitly excluded after finding
[PR #150](https://github.com/vltanh/phylogenetics-open-questions/pull/150), despite
its directory being absent from the initial local checkout.

## Literature search

Queries included the exact 2007 title, `super-quartet likelihood algorithm cache
incremental`, `super-quartet recalculation`, `super-quartet complexity`, and related
authors/titles. The author publication list and primary source were inspected.

Found related work:

- Wang et al. (2010), *A novel integrative phylogenetic analysis system*,
  [DOI](https://doi.org/10.1504/IJCBDD.2010.034462),
  [PubMed abstract](https://pubmed.ncbi.nlm.nih.gov/20693606/).
  The abstract describes integrative super-quartet analysis, without an exact
  quartic caching or quadratic-memory theorem. Full text was not accessible.
- A 2008 conference predecessor, *An Integrative Approach to Phylogenetic
  Inference*, was located through bibliographic search but not at full-text level.
- SuperQuartetPuzzling also uses the word superquartet, but combines likelihoods
  across genes on fixed taxon quartets; it is a different construction. No result
  from that literature is treated as a substitute for this source problem.

No matching exact update/count result was found in the inspected sources.
**Priority is not certified exhaustively.** In particular the 2008/2010 full texts
still need inspection before making a strong novelty or publication claim.
Memoization, finite-sum updates, Pascal summation and adversary arguments are classical;
the claimed contribution is their precise source-specific algorithm and counts.

## Formal and computational boundaries

- The library uses real weights and explicit finite sets, merge functions, legal
  executions, positive normalized three-split weights, and transcript sufficiency.
- Actual execution costs are recursions over cardinalities of concrete quartet sets.
  Their closed forms follow from proved active-size decrease and birth/death counts.
- Global freshness makes all births disjoint from earlier keys. The required-key
  union has the exact cache count, and any sufficient uniform transcript contains it.
- The paper's adaptive-algorithm lower-bound interpretation follows from ordinary
  transcript indistinguishability. The Lean statement is the precise finite information
  theorem, not an opaque hypothesis asserting query complexity.
- The proof library and Solution contain no intentional holes or new axiom declarations.
  The Challenge intentionally omits target proofs. Static inspection is not kernel checking.
- Python equivalence checks use exact rational arithmetic. The CFN integration case
  optimizes all edges over a finite two-point grid; no continuous-ML solver is supplied.
- Primitive loop work/memory and actual likelihood-solver runtime are not formalized.
  No statistical consistency, global-ML solution, or likelihood-specific hardness follows.

## Validation record

`checks/results.json` records the independent exact checks. `checks/audit_package.py`
checks copied definitions, exact target signatures, placeholder exclusions, metadata,
and the submission archive. The manuscript was compiled with LaTeX and rendered for
visual review.

## Remaining work

1. External novelty check, especially the inaccessible related full texts.
2. Compile and kernel-check the proof draft; run the pinned Comparator and NanoDa.
3. Integrate and benchmark a deterministic continuous-likelihood oracle.
4. Study certified approximate scores and explicit invalidation under global model updates.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
