# Scope, provenance, and verification record

## Question and selection

Catalogue question `stelar.2`, Islam et al. (2020), asks to formalize and develop algorithms for triplet consensus from unrooted gene trees by optimizing their rootings jointly with the species tree. The original discussion is at [doi:10.1186/s12864-020-6519-y](https://doi.org/10.1186/s12864-020-6519-y). The exact catalogue row is preserved in `question.tsv`.

This question was selected after screening repository main, the existing PR index, and prior-session exclusions. The initially screened `stelar.3` route was dropped: the current authors' STELAR-X repository already supports polytomies during inference through `--keep-polytomy-during-inference` and preserves them in final scoring. That extension is not claimed here.

The root-optimization result is a partial answer in the authors' intended direction: it shows that unrestricted optimization of their proposed objective does not yield a statistically consistent rooted species-tree estimator, even with error-free gene topologies. It supplies exact evaluation and certificates on the analyzed class. A general fast optimizer and a consistent replacement remain open.

## Primary-source audit

1. Islam et al. (2020), STELAR, [DOI](https://doi.org/10.1186/s12864-020-6519-y). The discussion explicitly proposes maximizing triplet agreement over input gene-tree rootings. The current theorem concerns that new objective; the existing correctly rooted-input consistency theorem has a different objective.
2. Allman, Degnan and Rhodes (2011), *Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent*, [DOI](https://doi.org/10.1007/s00285-010-0355-7), [author PDF](https://jarhodesuaf.github.io/papers/STfromUnrootedGTs.pdf). Root identifiability fails with four species but holds, with internal-length identifiability, from five species onward. The five-taxon example avoids the intrinsic quartet limitation.
3. Zaman, Momin and Bayzid (2026), [DOI](https://doi.org/10.1371/journal.pcbi.1014782). This paper studies empirical post-hoc root choices and leaves broader joint inference as further work. It does not state the exact joint maximum-root inconsistency result derived here.
4. [STELAR-X author repository](https://github.com/aaniksahaa/STELAR-X), inspected November 29, 2026. Its polytomy support motivated exclusion of the overlapping `stelar.3` route.

Targeted searches for root optimization, triplet agreement, caterpillar bias, and STELAR inconsistency found no matching published theorem. This is a bounded literature check, not a certification of historical priority.

## Exact claims

- Literal five-taxon score-difference polynomial, derived from an explicit finite genealogy process and exhaustive edge-root maximization.
- Uniform gap at least `49/240` for `u ∈ [0,1]`, `x,y ∈ [1/2,1]`; the closed-box sharp value occurs at `u=1`, a zero-length branch boundary. An open family of positive lengths lies inside the misleading region.
- The true species tree and competitor have identical unrooted topology. The failure is rooted topology/root inference.
- Exact maximizer characterization for all distributions on the three four-taxon gene quartets, including all ties and degeneracies.
- Exact finite-sample balanced-root exclusion criterion and its independent-product probability `p^m`, including `m=0`.
- The deterministic consequence of score convergence; the iid almost-sure statement uses a standard strong law as background.

## Formalization boundary

`Tree` is a literal binary labelled tree, with recursive leaf membership and displayed-triplet tests. `edgeRoots`/`allRoots` walk the underlying edges; finite source calculations compare the walk with direct quartet shapes, and independent checks compare it with unrooted split systems and a separate adjacency-graph rerooting algorithm.

`rootLaw` explicitly selects each unordered pair of lineages uniformly, records its binary merger, and repeats. The eighteen finite root laws are normalized and contain each label once. The branch weights for two and three lineages are the standard Kingman finite-time transitions, displayed in the paper. Their nonnegativity and normalization are formalized. A measure-theoretic construction of continuous-time exponential waiting variables and proof of the finite transition formula from that construction are background, not new formal theorems.

The paper's numbered Corollary 2 is the deterministic convergence implication exactly represented by the Lean targets. The following iid/SLLN inference is standard background outside this formal development. The Allman–Degnan–Rhodes identifiability theorem is cited background.

The draft imports Mathlib but declares no additional axioms and has no proof admissions outside Challenge. This is a source scan, not an executed transitive-axiom inspection. `scripts/Audit.lean` prepares that later inspection. Challenge/Solution identities are checked textually; Comparator and NanoDa have not been run.

## Independent checks and reviews

The main check uses exact rational arithmetic, all labelled rooted trees on four/five taxa, unrooted split grouping, and an independent exponential-coefficient ODE calculation of complete gene distributions. The second check builds the unrooted adjacency graph, suppresses the original root, roots all seven edges, and recomputes the entire root-gap table and symbolic polynomial. Their implementations do not import one another.

The coordinating agent independently verified the 15 unrooted topology probabilities and stronger competitor. A separate reviewer independently recovered every table cell, the symbolic formula and sharp bound. Another reviewer checked the Lean arithmetic and convergence source. A final manuscript review corrected the probability-one corollary into an explicit convergence statement so numbered-result correspondence is precise. No human review is claimed.

`checks/results.json` and `checks/source_audit.json` record what was executed. Lean compilation, kernel checking, transitive-axiom inspection, Comparator/NanoDa, and external submission remain pending.
