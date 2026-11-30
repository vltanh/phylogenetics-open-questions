# Selection, attribution, and remaining work

## Selection

- Primary catalogue question: `shekhar2018.2`, **Quartet inference / species-tree**, originating in Shekhar–Roch–Mirarab (2018), §4.2.
- Main branch at selection: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
- Existing main directories, remote branches, and PR search were checked. This question had no matching research directory or PR. The catalogue's prior improvement was retained.
- Excluded neighboring attempts: `shekhar2018.1`/`.3` (existing NJst/sample-complexity work), `astral-iii.1` (PR73), `distique.1` (PR87), quartet-response channels, and already published trusted-quartet insertion/nonbinary TREE-QMC work.

## Primary sources read

1. Shekhar, Roch, Mirarab. *Species Tree Estimation Using ASTRAL: How Many Genes Are Enough?* (2018), doi:10.1109/TCBB.2017.2757930. Original bipartition-cover question.
2. Uricchio, Warnow, Rosenberg. *An analytical upper bound on the number of loci required for all splits of a species tree to appear in a set of gene trees* (2016), doi:10.1186/s12859-016-1266-4. Original topology-free absorption/union bound; already discusses exact monophyly calculations as a possible refinement.
3. McNulty. *An Improved Bipartition Cover Bound for the Multispecies Coalescent Model*, arXiv:2604.09509v2, July28 2026. Full PDF read. Improves below-edge absorption and descendant-count bookkeeping. The finite positive cap and matching branch-uniform lower order are not in the inspected text.
4. Mehta, Bryant, Rosenberg. *The probability of monophyly of a sample of gene lineages on a species tree* (2016), doi:10.1073/pnas.1601074113. Page8006, **Finite, nonzero T**, and Eq13 establish the species-clade star lower envelope. This is prior work, not our theorem.
5. Rosenberg (2003), doi:10.1111/j.0014-3820.2003.tb00355.x, and Zhu–Degnan–Steel (2011), arXiv:1101.1311. The single-population clade, reciprocal-monophyly, and split formulas are credited.

## What is new in this draft

The upper cap is an application and exact minimization of established clade probabilities. Its novelty is modest on its own. The substantial result is the **matching worst-case taxon scale including log(n)**: the exchangeable split-collision lemma yields a second-moment obstruction for a central prefix window, and an explicit coupling transfers this to finite positive MSC branches. The combined bounds establish `Theta(2^n sqrt(n) log(n/δ))` for cover uniformly over arbitrary positive branch lengths.

No exhaustive novelty certification is claimed. A focused search for bipartition-cover lower bounds, star coalescent cover thresholds, and related clade/monophyly results did not locate this theorem. Independent expert comparison remains appropriate.

## Rejected or parked routes

- **False shortcut:** the probability of every true unrooted species split is minimized by a star tree. A five-taxon split has a finite-tree limit1/6 below the star value1/5. This is recorded and independently checked. The correct upper argument uses one rooted-clade side.
- **Single rare split only:** proves the exponential confidence lower bound but loses log(n). Replaced by the central-window second moment.
- **Joint clade formula expansion:** unnecessary. Compatibility and exchangeability give the needed pair bound directly.
- **Fixed positive f:** the present lower construction chooses f extremely small. Matching upper/lower bounds jointly in n and f, and comparison to quartet-score estimation requirements, remain open.
- **Estimated genes and heuristics:** no claim about error-prone gene trees, recombination, locus dependence, or ASTRAL's enlarged candidate sets.

## Formal scope

Finite event/expectation laws, actual independent deletion recursion, second moments, combinatorial uniqueness, collision counting, and all finite scalar certificates are proved in Lean source drafts. The finite law's standard MSC/Kingman identification is cited background and is explicitly visible as model probability inputs. No model-to-bound conclusion is assumed as a Lean axiom. Continuous-time MSC and Stirling are not reconstructed here. Compilation and kernel replay remain pending.
