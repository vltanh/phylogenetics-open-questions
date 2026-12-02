# Reconcile repeated species labels in the DLT dynamic program

`gorecki2004.4` · Section 6 (Future work), p. 324. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/gorecki2004/paper.pdf#page=9) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/gorecki2004/questions.toml#L61)

Extend the DLT reconciliation algorithm (Algorithm 1) to gene trees whose leaves are not uniquely labelled.

The revised exact/below dynamic program handles rooted binary gene trees with repeated species labels on a fixed time-consistent species graph in $O(|G||S|)$ time and space. Repeated occurrences can choose different unfolded copies. The implementation reproduces the published scenario table and distinguishes its loss convention from a conflicting displayed mixed-donor case.

## Results and evidence

- **Repeated species labels in fixed-graph DLT reconciliation** (resolution). All multiplicities are allowed on rooted binary gene trees for the given species graph. The package distinguishes the published table-verified loss convention from a conflicting displayed mixed-donor case and implements both. [Answer](../../../answers/answer--gorecki2004.4-leaf-occurrences.json) · [Scope record](../../../relationships/gorecki2004.4--answer--gorecki2004.4-leaf-occurrences.json)

Proofs and source comparisons are in [gorecki2004.4-leaf-occurrences/README.md](../../../answers/packages/gorecki2004.4-leaf-occurrences/README.md).

## Executable checks

- [answers/packages/gorecki2004.4-leaf-occurrences/verify.py](../../../answers/packages/gorecki2004.4-leaf-occurrences/verify.py) returned success. All 16 published scenario scores reproduced. 350 repeated-label/weight/convention oracle comparisons passed.

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 9.
