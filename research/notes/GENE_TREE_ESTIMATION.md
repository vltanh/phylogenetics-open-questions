# Gene tree estimation: research and verification queue

This batch develops four theoretical questions from `questions.tsv`, one directory per question. The manuscript statements are research drafts; no claim of independent human review or exhaustive novelty assessment is made.

**Verification status: complete.** All four Lean libraries and standalone submission packages pass the full build, standard-axiom audit, exact Challenge/Solution statement and dependency comparison, sandboxed Lean and NanoDa kernel checks, specification synchronization, and independent exact checks. Each comparator returns `accepted`. The checked proof-source commit is [`9c9bf8252d30978a4153171f11f34fdee4cbd1ce`](https://github.com/vltanh/phylogenetics-open-questions/commit/9c9bf8252d30978a4153171f11f34fdee4cbd1ce); see the [successful verification run](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271987865). Later changes to this batch summary and catalogue do not change those proof sources.

The 33 theorem targets are distributed as 6 Tuffley–Steel, 14 Neyman, 9 Huggins, and 4 Tria targets. Proof libraries and Solutions contain no `sorry`, `admit`, `native_decide`, or added axioms. Intentional proof holes occur only in the Challenge specifications. The permitted foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. All four `formalization.yaml` files validate against the official v0.4 schema.

Every paper has been rendered and visually checked. Cross-agent mathematical review checked the paper–Lean correspondence and led to an explicit nonempty-observation qualification for the classical parsimony formula; the general graph theorem handles empty observations directly. This is AI-assisted research, without independent human review or an exhaustive novelty guarantee. The packages are prepared for Palomar submission.

| Priority | Question | Result | Scope |
|---|---|---|---|
| 1 | [tuffley1997.1](../../drafts/tuffley1997.1-multistate-likelihood-maximizers/variants/tuffley1997.1-likelihood-maximizer-faces/) | Two endpoint deletion tests characterize every single-character likelihood maximizer; closed-face classification and deficit bounds | Arbitrary finite uniform random-cluster graphs; established equivalence to the classical symmetric tree model is cited background |
| 2 | [neyman1971.1](../../drafts/neyman1971.1-pairwise-information/) | Exact fibres, sharp ambiguity bound, necessary and sufficient positive-family criterion, exact conditional law and divergence | All alignment lengths and all positive five-category families; labelled-pattern information outside those five classes is excluded |
| 3 | [huggins2011.1](../../drafts/huggins2011.1-nonbinary-bayes-estimator/) | Complete Bayes-estimator phase diagram with a uniquely unresolved optimum for a binary-tree posterior | Six support trees; all 236 six-taxon split systems; a full real interval of posterior weights |
| 4 | [tria2010.3](../../drafts/tria2010.3-sbix-no-potential/) | A strict four-move cycle rules out a sign-compatible global SBiX potential | Authors' exponent k=5; strict integer metric; an explicit 26-site binary alignment and arbitrary invariant-site padding |

The first target is prioritized for its uniform characterization and practical membership test. Neyman's older question gives a complete finite-sample analysis of a specified compression. The two remaining author questions admit short, verifiable negative answers with robust extensions.

## Deferred candidates

- General globally optimal maximum-likelihood search (Felsenstein 1973): too broad for a short trustworthy closure; no generic optimizer is presented as solving it.
- Exact radius of a complete neighbor-joining topology region (Eickmeyer et al. 2008): an individual execution cone is simpler, but would not answer the full union-of-cones question.
- Fitch reconstruction monotonicity (Gascuel et al. 2010): retained as a separate analytic target, not mixed into the maximizer package.
- Minimum taxon count for the Bayesian counterexample: numerical searches alone do not prove a lower bound, so no minimality claim is made.

Each directory includes the paper source and PDF, a pinned Lean project, an independent exact checker, a theorem-to-code map, and standalone Palomar Challenge/Solution files with comparator configuration and metadata. The catalogue records the three general negative/classification answers as draft claims; Neyman remains partial because the positive five-category analysis does not address every labelled-pattern reduction or structural-zero family.
