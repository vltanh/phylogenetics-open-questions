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
- **Joint dependence on n and f:** closed at the exponential scale in the continuation below. The optimal constants within the exponential rate and exact multiplicative prefactors remain open.
- **Balanced blocks and exponential dependence on 1/f:** completed. The deterministic sum of maximal pair rates is below `2fm²`; independent Poisson clocks dominate every merger over the finite population schedule. Protected stems convert non-monophyly into a persistent incompatible clade, and an explicit packing/logarithmic estimate handles the few-block regime.
- **Estimated genes and heuristics:** no claim about error-prone gene trees, recombination, locus dependence, or ASTRAL's enlarged candidate sets.

## Formal scope

Finite event/expectation laws, actual independent deletion recursion, second moments, combinatorial uniqueness, collision counting, independent Bernoulli row sampling, and finite scalar certificates are proved in Lean source drafts. The finite law's standard MSC/Kingman identification is cited background and is explicitly visible as model probability inputs. For the triple theorem, the paper gives the binary ultrametric construction and identifies the standard two-/three-lineage waiting laws, uniform first pair, and independence across disjoint populations/loci. These continuous process facts are not reconstructed in Lean. No model-to-bound conclusion is assumed as a Lean axiom. Compilation and kernel replay remain pending.

## Closure pass: joint exponential scale, 29 November 2026

**Result status: Claimed**, against the original request for tighter bipartition-cover bounds. This classification concerns the mathematical scope of the draft, separately from its uncompiled Lean verification status.

The new finite balanced-block obstruction gives, for `n≥128`, `0<f≤1/1024`, and `0<δ<1/2`,

`(1/8) exp(min(n,1/f)/512) log(n/δ) ≤ K_(n,f)(δ) ≤ 3 exp(40 min(n,1/f)) log(n/δ)`.

Choose the largest dyadic `m≤min(n/4,1/(32f))` and pack `M=floor(n/(2m))≥2` blocks. Every block has two balanced `m`-taxon halves and a finite stem of length `(2m−1)m`. The bad-event complement consists of excessive early mergers, rooted monophyly of the designated half in the stem, or incomplete stem absorption. Its probability is at most `exp(-m/4)+32·2^(-m)+(2m−1)exp(-m)≤2exp(-m/4)`. The designated rooted-clade event is essential: an isolated block's unrooted split probability is not substituted for it. An outside taxon supplies the fourth incompatibility witness. A loss in the exponential constant absorbs the logarithmic packing loss when only two blocks fit.

The argument proves an exponential separation, along `n=4m`, `f=1/(32m)`, from the established `O(f^(-2)log(n/δ))` ASTRAL* guarantee. This is a lower bound for gene-split-only candidate searches; extra candidate splits may remove the obstruction. It does not claim a lower bound for every modern implementation's expanded search space.

### Source and novelty check

The cached primary paper was checked to be **arXiv:2604.09509v2, 28 July 2026**, by its first-page imprint. Its §3.4 and Appendix C.1.4 analyze sufficient bounds and their asymptotic improvement factors. The small-ball absorption scale `log s(f)~−π²/(2f)` is already in that work and is explicitly credited. The proof here gives a simple nonsharp constant for that prior upper input. Neither the inspected v2 text nor focused primary-source searches for bipartition-cover lower bounds supplied the protected-block actual cover lower bound. No exhaustive novelty guarantee is made.

The parent coordinating agent and a separate algorithm agent independently reviewed the new hand proof, including its finite population schedule, mixed-clade witness, and explicit constants. The algorithm agent identified and corrected the orientation of a binomial-symmetry invocation during Lean source review. The new checker uses exact pure-death transition polynomials at rational `exp(-f)`, rather than a simulation, to check the actual balanced-lineage moment input.

### Remaining beyond the claim

Optimal constants inside the exponential, exact prefactors in the joint short-branch regime, estimated gene trees, dependent loci, and expanded candidate sets are not resolved. No further constant optimization was pursued because the qualitative candidate-space separation and joint exponential scale answer the intended theoretical question.
