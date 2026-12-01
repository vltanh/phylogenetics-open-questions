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

The strengthening establishes **actual fixed-positive-length worst-case complexity `Theta_f(log(n/δ))`**, with a finite product obstruction from disjoint protected triples. McNulty §3.4 and Appendix C.1.4 establish logarithmic taxon asymptotics of sufficient bounds and discuss a geometric-variable heuristic. The inspected text does not establish the independent finite-tree obstruction proved here. The lower construction permits an arbitrary binary connector and all `n≥4`; it uses only independent local population events, not independence of full gene-tree split indicators. The exact finite stem probability, logarithmic inversion, wrong-pair incompatibility, and prescribed-length interpolation are proved in the new source module.

The prescribed-length interpolation is a quantitative consequence of the existing near-star coupling, not a separate MSC process theorem. It identifies a finite range of positive `f` retaining the exponential taxon obstruction and supplies a perturbed rare-split confidence bound. Taking the maximum of these lower bounds with the triple obstruction is valid. Taking the better of the uniform cap and existing positive-`f` upper bounds remains valid.

No exhaustive novelty certification is claimed. A focused search for bipartition-cover lower bounds, star coalescent cover thresholds, and related clade/monophyly results did not locate this theorem. Independent expert comparison remains appropriate.

## Rejected or parked routes

- **False shortcut:** the probability of every true unrooted species split is minimized by a star tree. A five-taxon split has a finite-tree limit1/6 below the star value1/5. This is recorded and independently checked. The correct upper argument uses one rooted-clade side.
- **Single rare split only:** proves the exponential confidence lower bound but loses log(n). Replaced by the central-window second moment.
- **Joint clade formula expansion:** unnecessary. Compatibility and exchangeability give the needed pair bound directly.
- **Joint dependence on n and f:** fixed-`f` logarithmic taxon order is now settled by the independent-triple obstruction, while its optimal coefficient as `f→0` remains open. The near-star interpolation controls only a very short positive-length regime.
- **Balanced blocks and exponential dependence on 1/f:** a possible stronger lower construction would retain many lineages in balanced blocks and bound a central split probability exponentially in the surviving count. A full proof still needs a uniform merger-count tail bound over the finite population schedule and a compatible independent packing argument. No exponential-in-`1/f` result is claimed or used.
- **Estimated genes and heuristics:** no claim about error-prone gene trees, recombination, locus dependence, or ASTRAL's enlarged candidate sets.

## Formal scope

Finite event/expectation laws, actual independent deletion recursion, second moments, combinatorial uniqueness, collision counting, independent Bernoulli row sampling, and finite scalar certificates are proved in Lean source drafts. The finite law's standard MSC/Kingman identification is cited background and is explicitly visible as model probability inputs. For the triple theorem, the paper gives the binary ultrametric construction and identifies the standard two-/three-lineage waiting laws, uniform first pair, and independence across disjoint populations/loci. These continuous process facts are not reconstructed in Lean. No model-to-bound conclusion is assumed as a Lean axiom. Compilation and kernel replay remain pending.
