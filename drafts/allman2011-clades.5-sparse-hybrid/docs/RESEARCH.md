# Selection, literature and repository audit

Audit date: November 29, 2026 (America/Chicago). Selected question:
`allman2011-clades.5`, from the 2011 paper's discussion, p. 104 in the journal.
Main snapshot when work began: `0960bcc7`.

## Repository exclusion screen

The audit inspected all fetched remote branch paths and history, not just
`main`, and searched GitHub pull requests in all states. Searches included
`allman2011-clades`, `clade inference`, `greedy consensus`, the exact `.3`, `.5`
and `.7` identifiers, plus root's full species-tree PR ledger.

Excluded prior work:

| Question | Existing work |
| --- | --- |
| `allman2011-clades.1` | Exchangeable clades, PR #25 |
| `allman2011-clades.2` | Clade-invariant uncertainty/calibration, PR #36 |
| `allman2011-clades.4` | Global clade-marginal branch-length recovery, PR #47, plus earlier checkpoint |
| `allman2011-clades.6` | Merger-history invariant construction, PR #125 |
| `allman2011-clades.8` | Five-taxon invariant ideals, PR #54, superseding clade portion of #13 |
| `allman2013.3` | Clade-summary STAR characterization, PR #48 |
| `allman2018-splits.1`, `.3` | Existing greedy/anomaly and six-taxon-root packages |

No earlier exact-question `.5` directory, commit subject, or all-state PR
was found. `.3` asks for a more ambitious full constraint-based method;
`.7` asks for higher-degree structure. Neither is claimed advanced here.
No existing directory or catalogue is changed.

## Primary literature read and queries

- Allman, Degnan, Rhodes (2011), *Determining species tree topologies from
  clade probabilities under the coalescent*, DOI
  https://doi.org/10.1016/j.jtbi.2011.08.006;
  author preprint https://arxiv.org/pdf/1103.0375 was downloaded and read.
  Theorem 6 gives exactly the nonempty-outside subset-sum invariant.
  Theorem 11 covers every false proper candidate (including size n−1)
  outside an exceptional parameter set. Corollary 12 takes a finite union.
  The final discussion proposes the hybrid studied here.
- Allman, Degnan, Rhodes (2013), *Species tree inference by the STAR method
  and its generalizations*, DOI https://doi.org/10.1089/cmb.2012.0101;
  author manuscript https://jarhodesuaf.github.io/papers/STARandGeneralizations.pdf.
  Original STAR already has a clade-frequency formula and is consistent.
  This answers the existence component of `.5`; the PR must say so.
- Degnan, DeGiorgio, Bryant, Rosenberg (2009), *Properties of consensus
  methods for inferring species trees from gene trees*, DOI
  https://doi.org/10.1093/sysbio/syp008. Greedy inconsistency is established
  background; our rational example illustrates that known regime.
- Hoeffding (1963), DOI https://doi.org/10.1080/01621459.1963.10500830,
  used only as the standard external concentration inequality.

Searches on two engines included `"clade invariants" algorithm species tree
inference hybrid`, `"clade frequencies" "hybrid" "invariants"`,
`"clade invariants" "algorithm"`, and the exact source title. They returned
the original proposal, STAR, and site-pattern/network invariants. No primary
source describing the same sparse outside-key hybrid was located. This is a
bounded priority search, not a certification of historical novelty.

## Chosen scope and stopped directions

A fresh polynomial-time sparse implementation is feasible because the
source's exponentially indexed invariant family has a grouped-coordinate
representation. This avoids repeating prior invariant calibration or
branch-identifiability packages. The paper proves a concrete estimator and
an all-size finite-error contract rather than claiming practical superiority
from a small computational sample.

The higher-degree `.7` route was not developed: a generic elimination recipe
would be too close to existing invariant-ideal work and too weak to justify
a new result. The full `.3` statistical constraint-fitting route is left for
a separate study; no partial theorem is being re-labelled as its solution.

## Remaining evidence needed

Integration review on December 1, 2026 completed the pinned build, all 33 targets, both kernels and a 208-declaration whole-library audit. Specialist priority review and a general finite-sample comparison with greedy remain open. Inferred-gene-tree calibration is a further extension; no empirical benchmark is added to the original theoretical task.
