# Sharp sequence-length separation for JC quartets with no common mechanism

Partial answer to `steel2011.2`. Steel asks whether a Jukes–Cantor no-common-mechanism model can need many more sites than a common-mechanism model under comparable branch length bounds. Definition 1 allows arbitrary fixed site parameters in the compact set with independent site patterns and a common topology. [Steel, 2011, pp. 102–103 and Theorem 1(ii)](https://doi.org/10.1093/sysbio/syq069)

For a resolved quartet with every edge fidelity in the same box `[rho, 1-delta]`, the tight worst-case sample lengths under CM and NCM scale respectively as `rho^(-4) delta^(-2) log(1/epsilon)` and `rho^(-8) delta^(-2) log(1/epsilon)`. The ranges are `0 < rho <= 1/8`, `0 < delta <= 1/4`, and `0 < epsilon <= 1/4`. A four-component prior on each of two different quartet topologies matches all proper marginals. The remaining fourth-order moments control the NCM lower bound. Conditioning removes the random parameter prior from the minimax claim. The information lower bounds also extend to every number of taxa by attaching the same rooted subtrees to the quartet. Tight bounds as a joint function of taxon count and branch lengths remain open.

Steel's published invariant margin already gives the order of the NCM upper bound. The package includes a short Fourier derivation, a direct common-mechanism estimator, and matching information bounds. [Steel, 2011, pp. 107–108](https://doi.org/10.1093/sysbio/syq069), [Štefankovič and Vigoda, 2007, Theorems 4–5 and Lemma 13](https://doi.org/10.1089/cmb.2006.0126), [Casanellas and Steel, 2017, Proposition 7 and Example 8](https://doi.org/10.1007/s00285-016-1055-8)

## Reproduce

```sh
python -B checks/verify.py
```

- [TeX](docs/paper.tex) and [rendered manuscript](docs/paper.pdf)
- [Two quartet scoring scans and exact law evaluator](code/quartet.py)
- [Lean package](lean/) with [Palomar metadata](lean/palomar/NCMQuartet/)
- [Standalone source archive](submission.zip) and [checksum](SHA256SUMS)

The draft Lean gives the actual quartet laws, the CM and NCM parameter spaces, and a finite randomized-estimator definition. It states eight targets, with a draft algebraic proof for the within- and between-cherry balancing equation and seven unfinished Solution proofs. Lean compilation and Comparator execution are deferred. The concentration argument and larger-tree extension are proved in the paper.

Research directed by The-Anh Vu-Le. Analysis, drafting, code and draft formalization by OpenAI Codex. The manuscript credits Mike Steel and the authors of the prior mathematical results.
