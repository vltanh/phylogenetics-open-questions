# Scope and source

[Rhodes, Section 6, Remark 14](https://doi.org/10.1109/TCBB.2019.2917204) asks for a way to use relative confidence in quartet calls within QDS. The input is one reported resolution per observed four-set. The score uses confidence as the cost of changing that call. The key distinction from the metric-weighted quartets of [Yourdkhani and Rhodes](https://doi.org/10.1007/s11538-020-00773-4) is that the weights need no branch-length interpretation.

## Error model

The analysis uses deterministic weighted loss. A positive-weight report need not be correct. For each target, form a list consisting of the target weight and, for each external taxon, the minimum weight among its replacements. Every partition of that list must have a side heavier than the error budget. This condition is exact for the information in the neighborhood alone. A simpler sufficient condition is that twice the budget be less than the sum of the list.

The [classical quartet-cleaning bound](https://doi.org/10.1007/3-540-48481-7_28) already gives the unweighted global error guarantee. The weighted method proves an exact local ambiguity criterion. It also gives an observable global certificate by comparing the candidate loss to alternative local scores. It does not purport to find an optimum on every input or estimate confidence from sequences.

## Application to trees

The [formal model](FORMALIZATION.md) proves the weighted recovery and certificate statements for finite report tables, with the reference table given by five-leaf cherry data or equivalently the associated placements. The manuscript describes the graph restriction, the simultaneous attachment of different leaves and the construction of the slot indices. The final topology guarantee uses the QDS metrization theorem and [neighbor joining on an exact tree metric](https://doi.org/10.1007/PL00008277).

The rigidity proof uses only the cherry equality on caterpillars. Its signed-weight switch applies for every finite label set. The positive constant-weight converse uses the published pendant and internal lengths. In the forced-error example Lean proves the criteria and minimizers at the first merge. Neighbor joining retains the selected cherry by construction. The [executable](../confidence_qds.py) implements the full reconstruction separately.
