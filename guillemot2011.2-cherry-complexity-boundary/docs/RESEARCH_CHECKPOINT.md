# Screened and deferred directions

Review date: 29 November 2026 (America/Chicago; 30 November UTC).
These are research checkpoints, not additional manuscripts or novelty claims.

## Leclerc 1995.3: the natural optimization route is already a published consequence

The question asks for a theoretical analysis of the MST-based map `d → t[d,B]`, including properties inherited from single linkage and an optimized objective (1995, pp. 233–234). The original Springer article was identified, but the available PDF endpoint redirected to subscription metadata. This screen used the later original-author generalization rather than claiming a fresh full reading of the 1995 text.

**Primary source:** Bruno Leclerc and Vladimir Makarenkov, *On some relations between 2-trees and tree metrics*, Discrete Mathematics 192 (1998), 223–249, DOI [10.1016/S0012-365X(98)00073-9](https://doi.org/10.1016/S0012-365X(98)00073-9). [Author-hosted full text](https://www.labunix.uqam.ca/~makarenkov_v/makarenv/2-trees.pdf).

Section 4.2.2, pp. 239–240, identifies the earlier MST-based construction. Theorem 3.2 says the completed tree function depends only on the weighted 2-tree, independently of elimination order. Theorem 4.7 and its proof give the pointwise inequality `t ≤ t_(Γ,t)` for every tree dissimilarity `t`. Section 5.2 states that the original MST completion is a tree dissimilarity and is a metric when the input is a metric. The relevant inequality was checked against the rendered PDF page because extraction reversed one nearby explanatory inequality.

Fix a weighted 2-tree `(Γ,d)` whose completion `F=t_(Γ,d)` is a tree dissimilarity. Any tree dissimilarity `t` agreeing with `d` on Γ has `t_(Γ,t)=F`, hence `t≤F`. The completion itself is feasible, so it is the greatest feasible completion. It consequently maximizes every coordinatewise increasing objective and uniquely maximizes any positive weighted sum of all pairwise entries. This is the obvious all-size objective characterization, but it follows immediately from the published 1998 theorems. It was therefore excluded as a new result.

Remaining scope: a materially new stability, approximation or axiomatic theorem might still be possible. None was established in this screen. The checkpoint does not claim that every property contemplated in 1995 was settled.

## Leclerc 1995.4: substantial published coverage

The representing-tree/MST surrogate-contraction route already appears in Choi, Tan, Anandkumar and Willsky, *Learning Latent Tree Graphical Models* (2011), Lemma 8 and proof: [author PDF](https://people.csail.mit.edu/myungjin/publications/latentTree.pdf). Kalaghatgi and Lengauer, *Computing phylogenetic trees using topologically related minimum spanning trees*, JGAA 21(6), 1003–1025 (2017), [DOI 10.7155/jgaa.00447](https://doi.org/10.7155/jgaa.00447), analyze tie failures and vertex-order MSTs and supply polynomial construction algorithms. Re-proving that route would duplicate existing work; no new result is claimed.

## Leclerc 1995.5: previous repository attempt

PR [#41](https://github.com/vltanh/phylogenetics-open-questions/pull/41) already explored `leclerc1995.5-star-mst-ultrametric`, including the equal-star reduction from continuous ultrametric squared-loss fitting. The recorded earlier commit is `3a72333a753528f9cccbcad2e7e633e0d1c4fde9`. PR [#50](https://github.com/vltanh/phylogenetics-open-questions/pull/50) records parking the same direction. This question was excluded under the requirement to avoid previously worked questions.

## Warnow 1994.3: screened and deferred

The fixed-state perfect-phylogeny question was considered as a backup. The screen did not produce a short improvement beyond the known exponential dependence on the number of states. No new theorem, hardness statement or priority claim was established, and no draft package was made. The remaining challenge is the catalogue's sharper state-dependent compatibility bound, not a relabelling of the known exponential algorithm.

## Selected Guillemot route and its stopping point

The basic caterpillar/string/feedback-vertex-set identification was first treated as background because the 2011 paper explicitly credits that string equivalence. The unrestricted nearest-anchor lemma then supplied a distinct advance: it removes all protected-label restrictions from the common-anchor reduction and proves a sharp two-cherry hardness boundary. Those uniform results are fully developed in this directory. Classification of other structural families, arbitrary-weight extensions and different input-consistency models remain outside the paper.
