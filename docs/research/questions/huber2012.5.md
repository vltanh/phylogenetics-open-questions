# Aho cuts and cycle alternatives for incomplete trinets

`huber2012.5` · Section 8 (Discussion), p. 735. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/huber2012/paper.pdf#page=22) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/huber2012/questions.toml#L60)

Is there an Aho-type algorithm to decide whether an arbitrary (not necessarily dense) set of 1-nested trinets encodes a 1-nested network, and can it be adapted into Min-Cut type algorithms for building 1-nested networks from trinet sets?

A draft on GitHub gives a single exponential Aho-type recursion with cycle alternatives and a polynomial minimum-cut heuristic exact on compatible rooted triplets. Polynomial recognition of uniqueness among 1-nested networks is equivalent to $\mathrm P=\mathrm{NP}$. Exact counting for $h$ missing triples takes $61^h$ times a polynomial.

For a trial split into root units, each reported cherry forces a pair to stay together. A cycle spanning the reported leaves forces all its taxa together. A connected constraint graph rules out a sum of root units, while a single cycle remains possible. The minimum cut bounds the cost of a split and only strict excess permits pruning. The exact search retains ties to count realizations.

The [weighted solver](../../../answers/packages/huber2012.5-sparse-completion/solve.py) uses pair contexts. The [polynomial construction](../../../answers/packages/huber2012.5-sparse-completion/mincut.py) selects a minimum cut recursively. Its tree guarantee applies when the rooted triplets are jointly compatible.

## Scope and evidence

For the within-class convention in Section 8, polynomial recognition is equivalent to $\mathrm P=\mathrm{NP}$. The draft gives an exact recursion using Aho components and cycle alternatives, plus a polynomial minimum-cut heuristic with a guarantee for compatible triplets.

[Manuscript](../../../answers/packages/huber2012.5-sparse-completion/docs/paper.pdf) · [Lean proof map](../../../answers/packages/huber2012.5-sparse-completion/README.md) · [Answer](../../../answers/answer--huber2012.5-sparse-completion.json) · [Scope record](../../../relationships/huber2012.5--answer--huber2012.5-sparse-completion.json)
