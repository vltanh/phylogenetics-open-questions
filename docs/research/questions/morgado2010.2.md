# Encode quartet agreement in a single native optimization call

`morgado2010.2` · Section 7 (Conclusions), p. 385. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/morgado2010/paper.pdf#page=23) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/morgado2010/questions.toml#L11)

Integrate SMT solvers better for solving optimization problems, to obtain more effective solutions to the MQC problem.

The quartet objective in equation (24) can be optimized directly by giving each agreement formula unit weight in the native optimizer of Z3. This preserves the optimum and all optimal ties. The original authors already tested MaxSMT; a runtime improvement on their quartet benchmarks remains unverified.

## Results and evidence

- **Native SMT optimization and the maximum quartet objective** (partial answer). A direct semantics-preserving integration is available via Eq. (24). Improved performance on the original quartet benchmarks has not been shown in this comparison. [Answer](../../../answers/answer--morgado2010.4-native-optimization.json) · [Scope record](../../../relationships/morgado2010.2--answer--morgado2010.4-native-optimization.json)

Proofs and source comparisons are in [morgado2010.4-native-optimization/README.md](../../../answers/packages/morgado2010.4-native-optimization/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 23.
