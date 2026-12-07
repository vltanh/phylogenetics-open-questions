# Lean claim map

| Manuscript scope | Lean declaration |
| --- | --- |
| Binary trees on the anchored backbone and their raw RF distance | `CappedRF.cornerBinary` and `CappedRF.cornerDistance` |
| RF distances with unresolved variable positions and arbitrary-decision rounding | `CappedRF.partialCubeDistance` and `CappedRF.roundDecision` |
| Midpoint score for antipodal rows and the threshold on either output space | `CappedRF.pairedScore` and `CappedRF.decisionEquivalence` |
| Cover enumeration of maximal observed split families and the binary loss comparison | `CappedRF.cover_recovers_maximal` and `CappedRF.binary_risk_mono` |
| A maximal observed split family at some optimum, given binary completion | `CappedRF.maximalOptimum_of_completion` |

The rooted inclusion graph of the anchored split sides realizes the phylogenetic tree after the outgroup is attached. The manuscript uses that representation for the polynomial reduction, binary completion and the runtime analysis. Gillis and Vavasis provide the published sign-matrix hardness theorem. Lean proves the exact threshold equivalence on the finite split model. [Manuscript](docs/paper.pdf) · [Comparator](lean/palomar/CappedRF/comparator.json)
