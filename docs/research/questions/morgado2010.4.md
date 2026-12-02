# Identify an SMT solver with native optimization

`morgado2010.4` · Section 7 (Conclusions), p. 385. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/morgado2010/paper.pdf#page=23) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/morgado2010/questions.toml#L25)

Develop SMT solvers capable of natively solving optimization problems.

Bjørner, Phan and Fleckenstein implemented native linear optimization and weighted MaxSMT in Z3. Its optimization interface accepts the hard structural constraints and unit-weight agreement formulas of the original quartet encoding in one instance.

## Results and evidence

- **Native SMT optimization and the maximum quartet objective** (resolution). An implemented SMT solver with a native optimization interface exists, including soft constraints and bounded linear integer objectives. [Answer](../../../answers/answer--morgado2010.4-native-optimization.json) · [Scope record](../../../relationships/morgado2010.4--answer--morgado2010.4-native-optimization.json)

Proofs and source comparisons are in [morgado2010.4-native-optimization/README.md](../../../answers/packages/morgado2010.4-native-optimization/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 23.
