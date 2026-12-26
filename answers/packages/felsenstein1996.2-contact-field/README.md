# Exact likelihood for phylogenetic rates on a protein contact graph

For `felsenstein1996.2`, the [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) gives a model for a family alignment, a phylogeny, and a supplied contact map. Each column takes a hidden structural class and substitution rate. Transition factors correlate states along the sequence, and contact factors can correlate them across distant positions in the fold. Given the states, ordinary amino-acid tree likelihoods apply to separate columns. The joint state prior has its own normalizer, so the likelihood is the ratio of two partition sums.

- Variable elimination evaluates both sums in `O((n + |E|) K^(w+1))` arithmetic operations after pruning and given an order of induced width `w` on the union of sequence and contact edges. Here `n` is the alignment length and `K` the number of hidden states.
- A noncrossing contact map has width at most two even if some contacts span arbitrarily many columns.
- On arbitrary supplied graphs, exact normalized likelihood is #P-hard. The reduction keeps the contact weights and emissions strictly positive and uses one reversible 20-state substitution generator at two positive speeds on the same two-tip phylogeny. The hardness theorem concerns unrestricted abstract graphs. The model takes the contact map as input.

## Run the evaluation

`python code/evaluate.py model.json` returns the exact rational likelihood and the induced width used in evaluation. The input is a JSON object with `initial` (one probability per hidden state), `transitions` (one square matrix per adjacent pair of sites), `contacts` (triples of ordered zero-based column indices and a positive matrix), and `emissions` (one array of precomputed pruning likelihoods in `[0, 1]` per column). Weights can be integers or rational strings. An optional `order` supplies an elimination order. The default min-fill heuristic computes an order whose achieved width is reported with the result.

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

`python checks/verify.py` compares the exact-rational implementation with direct summation on the chain and on graphs with nested and crossing contacts. It independently prunes the synthetic two-tip example and checks the exact decoding and bit bound on small graphs. Run `python checks/verify_width.py` to enumerate width witnesses on small noncrossing graphs.

## Sources and formalization

Thorne, Goldman and Jones model latent structural classes using a sequence HMM with class-specific phylogenetic emissions. Huang and Golding model continuous log substitution rates under a spatial Gaussian-process prior. The finite-state contact model combines adjacent transitions and contact factors on the same latent class and rate states. [Felsenstein and Churchill (1996)](https://doi.org/10.1093/oxfordjournals.molbev.a025575) · [Thorne, Goldman and Jones (1996)](https://doi.org/10.1093/oxfordjournals.molbev.a025627) · [Huang and Golding (2014)](https://doi.org/10.1371/journal.pcbi.1003429)

- [Lean scope and verification](LEAN.md)
- [Standalone Lean archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)
- [Credits](docs/CREDITS.md)
