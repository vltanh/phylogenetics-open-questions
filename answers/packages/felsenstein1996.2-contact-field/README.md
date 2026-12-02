# felsenstein1996.2 — Exact likelihood for phylogenetic rates on a protein contact graph

The [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) gives a model for a family alignment, a phylogeny, and a supplied contact map. Each column takes a hidden structural class and substitution rate. Transition factors correlate states along the sequence, and contact factors can correlate them across distant positions in the fold. Given the states, ordinary amino-acid tree likelihoods apply to separate columns. The joint state prior has its own normalizer, so the likelihood is the ratio of two partition sums.

- Variable elimination evaluates both sums in `O((n + |E|) K^(w+1))` arithmetic operations after pruning and given an order of induced width `w` on the union of sequence and contact edges. Here `n` is the alignment length and `K` the number of hidden states.
- A noncrossing contact map has width at most two even if some contacts span arbitrarily many columns.
- On arbitrary supplied graphs, exact normalized likelihood is #P-hard. The reduction keeps the contact weights and emissions strictly positive and uses one reversible 20-state substitution generator at two positive speeds on the same two-tip phylogeny. The hardness theorem concerns unrestricted abstract graphs. The model takes the contact map as input.

## Run the evaluation

`python code/evaluate.py model.json` returns the exact rational likelihood and the induced width used in evaluation. The input is a JSON object with `initial` (one probability per hidden state), `transitions` (one square matrix per adjacent pair of sites), `contacts` (triples of ordered zero-based column indices and a positive matrix), and `emissions` (one array of precomputed pruning likelihoods per column). Weights can be integers or rational strings. An optional `order` supplies an elimination order. The default min-fill heuristic computes an order whose achieved width is reported with the result.

```json
{
  "initial": ["1/2", "1/2"],
  "transitions": [
    [["3/4", "1/4"], ["1/4", "3/4"]],
    [["3/4", "1/4"], ["1/4", "3/4"]]
  ],
  "contacts": [[0, 2, [[2, 1], [1, 2]]]],
  "emissions": [["3/10", "1/10"], ["1/5", "2/5"], ["4/5", "1/5"]]
}
```

`python checks/verify.py` compares the exact-rational implementation with direct summation on the chain and on graphs with nested and crossing contacts. It independently prunes the 20-state two-tip example and checks the reduction on every labeled simple graph with up to four vertices.

## Prior work and formalization

Felsenstein and Churchill's p. 100 proposal places the dependence between latent rate and structure states. Thorne, Goldman and Jones's protein model assigns a substitution matrix to each hidden structural class on a sequence path. Marsh's analysis uses a fixed partition of residues into spatial clusters. Bordner and Mittelmann put spatial factors on amino-acid identities and approximate the marginal likelihood. Yang et al.'s Phylo-HMRF uses spatial states with continuous-trait phylogenetic emissions for chromatin contact frequencies. The present draft applies standard graph elimination to the normalized latent-rate amino-acid likelihood and proves hardness for this likelihood ratio. [Source question](https://doi.org/10.1093/oxfordjournals.molbev.a025575) · [Protein structural HMM](https://doi.org/10.1093/oxfordjournals.molbev.a025627) · [Spatial rates](https://doi.org/10.1007/s00239-008-9183-4) · [Protein factor graphs](https://doi.org/10.1093/molbev/mst240) · [Phylo-HMRF](https://doi.org/10.1016/j.cels.2019.05.011)

The [Lean project](lean/) pins Lean and Mathlib and contains a standalone Palomar Challenge and Solution. The eight theorem proofs in the draft library are unfinished. Lean compilation is deferred. The integer recovery and a polynomial bit-length bound from the hardness proof are stated in Lean. Valiant's complexity-class result is invoked in the manuscript. [Formalization scope and credit](docs/CREDITS.md)
