# Bound quartet inconsistency on complete singly resolved input

`gramm2003-consensus.6` · Chapter 6 introduction, p. 86; Section 9.2, p. 158. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/gramm2003-consensus/paper.pdf#page=100) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/gramm2003-consensus/questions.toml#L67)

Can Minimum Quartet Inconsistency be approximated within a factor of at most $n$, or even a constant factor? No approximation better than factor $n^2$ is known.

A draft on GitHub gives a deterministic $n$-approximation on complete singly resolved unweighted quartet tables. A second draft on GitHub gives a deterministic $O(\log n)$ approximation on the same inputs. These bounds answer the first target in the problem list. A constant-factor approximation remains open.

## Results and evidence

- **A linear-factor approximation for minimum quartet inconsistency** (partial answer). Theorem 5 gives a deterministic polynomial-time n-approximation on every complete, singly resolved, unweighted table on n taxa. This answers the first target. A uniform constant is still open. See answers/packages/gramm2003-consensus.6-quartet-scope/README.md for the source comparison. [Answer](../../../answers/answer--gramm2001.1-linear-quartet-approximation.json) · [Scope record](../../../relationships/gramm2003-consensus.6--answer--gramm2001.1-linear-quartet-approximation.json)
- **A logarithmic approximation for complete minimum quartet inconsistency** (partial answer). Theorem 1 gives a deterministic polynomial-time $O(\log n)$ approximation on the same inputs, and combines it with the $n$ bound for small $n$. The constant-factor target remains open. See answers/packages/gramm2003-consensus.6-quartet-scope/README.md for the source comparison. [Answer](../../../answers/answer--gramm2003-fixedparameter.1-logarithmic-quartet-approximation.json) · [Scope record](../../../relationships/gramm2003-consensus.6--answer--gramm2003-fixedparameter.1-logarithmic-quartet-approximation.json)

Proofs and source comparisons are in [gramm2001.1-linear-quartet-approximation/README.md](../../../answers/packages/gramm2001.1-linear-quartet-approximation/README.md), [gramm2003-consensus.6-quartet-scope/README.md](../../../answers/packages/gramm2003-consensus.6-quartet-scope/README.md), [gramm2003-fixedparameter.1-logarithmic-quartet-approximation/README.md](../../../answers/packages/gramm2003-fixedparameter.1-logarithmic-quartet-approximation/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 100.
