# Numerical identification from six taxa under parsimony-informative filtering

This draft addresses [allman2010.2](../../../questions/allman2010.2.json) from Allman, Holder and Rhodes, *Estimating trees from filtered data* (2010), Introduction and Theorem 6. Their theorem gives a uniform numerical reconstruction result on known trees with at least seven leaves. Their four- and five-leaf results appear in Section 3 and Appendix D.

- Positive nonsingular three-state general Markov models on every known six-leaf tree have identifiable numerical parameters up to the usual symmetries. Twelve pivot certificates recover the full law on the two resolved shapes. Identity edges extend the calculation to multifurcations.
- On the known six-leaf star, a continuous family of positive nonsingular binary general Markov models has the same filtered law and different pendant determinants.
- For the symmetric continuous-time binary model on the known six-leaf star, balanced anchor assignments determine all positive finite lengths, including when five or six pendant lengths coincide.

The general Markov counterexample prevents a uniform six-leaf theorem across all models and shapes. The binary case on nonstars and the case of four or more states at six leaves remain open here. The five-leaf symmetric equal-cherry exceptions are covered by [PR 16](https://github.com/vltanh/phylogenetics-open-questions/pull/16). The six-leaf topology question is separate and is addressed in [PR 1292](https://github.com/vltanh/phylogenetics-open-questions/pull/1292).

## Manuscript and verification

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- `python checks/verify.py` checks the manuscript's twelve rows against all three-state words and tests the binary star formulas with exact fractions.
- `python checks/explore.py` reproduces the searches where the pivot closure is incomplete for two and four states.
- `python checks/sync_palomar.py` checks that the Challenge and Solution use the draft library signatures.
- `python checks/package.py` verifies the deterministic [standalone Palomar source package](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256).

[Model.lean](lean/FilteredNumerical/Model.lean) defines the finite state model, filters, pivot and star parameters. [Results.lean](lean/FilteredNumerical/Results.lean) states the pivot lemma and four numbered results, with Theorem 2 stated in three parts. Its parameters are compared at a fixed internal root, with hidden-state permutations fixing all leaf labels. Branch lengths are represented by their strictly monotone fidelities. The source records six unfinished library proofs, covering the pivot, completion and refinement, reconstruction from the joint law, the three-state symmetric specialization, and both binary star arguments. The embedded-matrix observation in the proof of Theorem 3 is explained in the manuscript and is outside the Lean targets. Lean elaboration, kernel checking and Comparator are deferred.

Elizabeth S. Allman, Mark T. Holder, and John A. Rhodes formulated the question and supplied the seven-leaf proof. The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematical arguments, checks, manuscript and Lean draft for Formal Phylogenetics.
