# Global word spectra under TKF91

For every fixed word length bound and two fixed TKF91 trees on the same labelled taxa with positive pendant edges, the joint laws of complete word counts retain positive overlap as the equilibrium insertion-to-deletion ratio tends to one. The conclusion also holds when the observation includes root and leaf lengths, bounded endpoint strings and a fixed number of independent loci.

For a fixed ancestral length with independent stationary letters, equal insertion and deletion rates give overlap for every pair of candidates. At unequal rates, the overlap persists exactly when each labelled tip has the same depth on the two trees. Otherwise the length of a single tip gives a consistent test with error of order the inverse ancestral length.

Independent ancestral families and buffered word replacements supply fair binomial coordinates for the global count vector. Integer circulation coordinates determine all the redundant counts. The probability of each count vector in a common central box offsets the number of vectors in the box.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the all-size central binomial bound, normalized finite and countable shifted-binomial laws, local smoothing and common-box overlap under explicit history assumptions, and the word-reader and protected-replacement identities. The manuscript supplies the continuous-time family law, integer Euler realizations, the mean and tag-count estimates and the equilibrium argument.

```sh
cd lean
lake build
```

[Central binomial bound](lean/IndelSpectra/CentralBinomial.lean) · [Countable overlap](lean/IndelSpectra/CountableSmoothing.lean) · [Palomar metadata](lean/palomar/IndelSpectra/formalization.yaml) · [Standalone archive](submission.zip)

## Related work and credits

Fan, Legried and Roch established the length obstruction under TKF91 and the fixed-word obstruction under the CFN substitution model. Xue, Legried and Fan formulated the TKF91 extension. [Length result](https://doi.org/10.1007/s11538-020-00801-3) · [Word counts under CFN](https://doi.org/10.1214/22-AAP1805) · [TKF91 question](https://arxiv.org/html/2410.09620v2)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, manuscript and Lean formalization. [Apache-2.0](LICENSE)
