# Retain Neyman’s five equality classes under hot and cold site rates

`neyman1971.2` · Section 3, p. 11. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/neyman1971/paper.pdf#page=11) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/neyman1971/questions.toml#L21)

"Refine the sample space and models to account for distinctions among sites, such as ""hot"" and ""cold"" sites with different substitution rates."

For observed independent site-rate classes, Neyman’s five equality-pattern counts form a separate multinomial for each class. With independently drawn hidden classes, their weighted cell probabilities give one multinomial for the observed counts. A draft on GitHub derives both forms from partitioned tree likelihoods.

## Results and evidence

- **Hot and cold sites in the five-pattern sample space** (resolution). Observed site-rate classes give a product of multinomial distributions on Neyman’s five equality categories. With independent hidden classes their weighted cell probabilities give one multinomial on the observed categories. [Answer](../../../answers/answer--neyman1971.2-site-rate-categories.json) · [Scope record](../../../relationships/neyman1971.2--answer--neyman1971.2-site-rate-categories.json)

Proofs and source comparisons are in [neyman1971-site-and-jump-models/README.md](../../../answers/packages/neyman1971-site-and-jump-models/README.md).

Source-page evidence for this comparison: approximate character match 98.44%; page needs confirmation. Physical PDF page(s): 11.
