# Gene tree estimation: research and verification queue

This batch develops four theoretical questions from `questions.tsv`, one directory per question. The manuscript statements are research drafts; no claim of independent human review or exhaustive novelty assessment is made.

**Verification status: pending.** Independent exact checks pass, but the complete Lean builds have not yet passed. Local shared-memory pressure killed even import-only Mathlib checks, so the draft pull request includes isolated GitHub Actions jobs. Until those jobs pass and the axiom/statement audits are complete, the packages must not be called verified or submission-ready.

| Priority | Question | Result being checked | Scope |
|---|---|---|---|
| 1 | [tuffley1997.1](tuffley1997.1-likelihood-maximizer-faces/) | Two endpoint deletion tests characterize every single-character likelihood maximizer; closed-face classification and deficit bounds | Arbitrary finite uniform random-cluster graphs; established equivalence to the classical symmetric tree model is cited background |
| 2 | [neyman1971.1](neyman1971.1-pairwise-information/) | Exact fibres, sharp ambiguity bound, necessary and sufficient positive-family criterion, exact conditional law and divergence | All alignment lengths and all positive five-category families; labelled-pattern information outside those five classes is excluded |
| 3 | [huggins2011.1](huggins2011.1-nonbinary-bayes-estimator/) | Complete Bayes-estimator phase diagram with a uniquely unresolved optimum for a binary-tree posterior | Six support trees; all 236 six-taxon split systems; a full real interval of posterior weights |
| 4 | [tria2010.3](tria2010.3-sbix-no-potential/) | A strict four-move cycle rules out a sign-compatible global SBiX potential | Authors' exponent k=5; strict integer metric; an explicit 26-site binary alignment and arbitrary invariant-site padding |

The first target is prioritized for its uniform characterization and practical membership test. Neyman's older question gives a complete finite-sample analysis of a specified compression. The two remaining author questions admit short, verifiable negative answers with robust extensions.

## Deferred candidates

- General globally optimal maximum-likelihood search (Felsenstein 1973): too broad for a short trustworthy closure; no generic optimizer is presented as solving it.
- Exact radius of a complete neighbor-joining topology region (Eickmeyer et al. 2008): an individual execution cone is simpler, but would not answer the full union-of-cones question.
- Fitch reconstruction monotonicity (Gascuel et al. 2010): retained as a separate analytic target, not mixed into the maximizer package.
- Minimum taxon count for the Bayesian counterexample: numerical searches alone do not prove a lower bound, so no minimality claim is made.

Each completed directory is intended to include the paper source and PDF, a pinned Lean project, an independent exact checker, a theorem-to-code map, and standalone Palomar Challenge/Solution files. Intentional `sorry` placeholders belong only to Challenge specifications.
