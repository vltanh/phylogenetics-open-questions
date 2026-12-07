# Wrong-root UMDC witnesses on larger binary species trees

Alanzi and Degnan ask whether finite branch lengths make unrooted minimize-deep-coalescence (UMDC) inconsistent on every rooted binary species shape with six to eight taxa. Their five-taxon analysis gives a strict expected-score advantage for a pseudocaterpillar over a caterpillar or balanced generating tree at positive finite lengths. Their Discussion proposes embedding these examples through long pendant branches. [Published Results and Discussion](https://doi.org/10.1371/journal.pone.0251107)

The [all-shape construction](../../../answers/packages/alanzi2017.1-umdc-all-shapes/docs/paper.pdf) provides finite positive lengths on every rooted binary topology with at least six leaves. Its competitor is a different rooting of the correct full unrooted topology. The strict expected-score advantage implies eventual exclusion of the generating rooted tree almost surely under independent loci. This answers the existence question, including when candidates are restricted to the correct unrooted topology. [Catalogue answer](../../../answers/answer--alanzi2017.1-umdc-all-shapes.json)

## Exact score and multispecies-coalescent transfer

A path of length four gives a caterpillar quotient by collapsing side subtrees. At smaller height, each root side contains at most four leaves. With at least six leaves, one side can be pruned to a triple and the other to a pair, producing the balanced quotient. The selected pendant blocks partition the original leaf labels.

The grafting identity permits disagreement between each rooted gene block and its matching species block. The block cost is the same for either candidate rooting. The minimum over all gene-root edges is attained on a quotient edge because moving a root inside a block to its attachment does not increase the total cost.

The quintet costs use the minimum over all gene-root edges. In the published Table 2, the caterpillar cost of \(U_9\) is printed as \(3\). Rooting it as `(((a,d),(b,c)),e)` gives lineage counts \(2,2,1\) for the three internal proper caterpillar clades, hence cost \(2\). The balanced cost of \(U_{13}\) is printed as \(2\). Rooting it as `(((b,c),a),(d,e))` gives cost \(1\), with the extra lineage on the \(ab\) clade. Enumeration of every gene root gives these minima. The positive quintet gaps follow using the quintet probability laws and these direct costs. [Published Table 2](https://doi.org/10.1371/journal.pone.0251107.t002) · [Quintet probability laws](https://doi.org/10.1007/s00285-010-0355-7)

Sufficiently long stems make all blocks collapse to single lineages with high probability. Given collapse, the independent population processes above the stems give the same quintet distribution used in the score calculation. A uniform perturbation bound controls every outcome where a block fails to collapse, so finite lengths suffice for a strict expected advantage.

## Verification scope

The archived Lean solution proves the graph-score and grafting identities, the unlabeled quotient theorem, the quintet score and minimizer calculations, and the isolation and sampling bounds under the stated recurrence, finite law and independence hypotheses. The manuscript realizes the pruning on the original labels and supplies the continuous-time multispecies-coalescent holding-time and conditional-law arguments. [Lean correspondence and replay](../../../answers/packages/alanzi2017.1-umdc-all-shapes/README.md) · [Standalone archive](../../../answers/packages/alanzi2017.1-umdc-all-shapes/submission.zip)
