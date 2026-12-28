# Related results

## Three-blob detection under displayed trees

[Allman, Ané, Baños and Rhodes (2025)](https://doi.org/10.1007/s11538-025-01545-8) define the displayed-tree model in Definition 8. Section 5.6 leaves A-3blob open for DT after showing the failure of particular coalescent tests. The global choice of parent at a hybrid per locus applies to all pendant samples. Equality of the full topology law in the [counterexample](docs/paper.pdf) rules out every quartet CF test on the exhibited family.

The support and covariance criteria use joint within-locus distances. [Xu and Ané (2023)](https://doi.org/10.1007/s00285-022-01847-8) study what can be recovered from average distances. The moving tree arc in [Exchange.lean](lean/ThreeBlob/Exchange.lean) supplies the metric signal directly on the switching graph. The reconstruction consequence uses Definition 7, Lemma 4.2, Theorem 4.5 and Propositions 5.1 to 5.3 of Allman et al. It requires the full metric law on the specified binary C4 class.

## Related catalogue questions

For `allman2023.6`, [Allman, Baños, Garrote-López and Rhodes (2024), Proposition 22](https://doi.org/10.1007/s11538-024-01339-4) give the length formula `t = −log(3 CF_discordant)` for an edge defined by a quartet under the coalescent, at arbitrary network level. A cut edge incident to a complex blob need not come with this witness. That distinction matters when extending identifiability beyond level one.

For `tinnik.6`, [Allman et al. (2025), Proposition 5.1](https://doi.org/10.1007/s11538-025-01545-8) give generic tree-of-blobs identifiability under DT and under the independent and common inheritance models of the network multispecies coalescent. The tree of blobs contracts each blob and hence leaves the status of its degree-three nodes unresolved.
