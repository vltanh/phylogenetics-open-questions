# Sparse QS-Net septet evaluation and certificates for positive full splits

With positive rational sextet weights on s distinct six-taxon supports, the algorithm streams exactly the positive 3|4 weights using O(n + s + s(n − 6)) expected dictionary and arithmetic operations and O(n + s) working storage. Constant positive input shows that dense output can require all 35 binomial(n, 7) weights.

An anchored certificate decodes each positive full split with at least four taxa on each side. The certificate count bounds the number of such splits by a polynomial. The general runtime question for alignment preprocessing and dense reconstruction remains open.

## Run the synthetic seven-taxon example

    python3 code/sparse_septets.py checks/dna_counterexample.json
    python3 code/reconstruct_full.py checks/dna_counterexample.json

Both commands return the split 123|4567 with weight 1/6. The first also accepts a rational sextet table. The second accepts either that input or a table of septet weights. The three-column example refutes the six-taxon zero-extension rationale in the source article. The released code initializes seven-taxon weights.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean, NanoDa and verified Con-Ron accepted all 45 original targets. The proofs cover exact sparse omission and ownership, candidate counts, the star family, the three-column example and the positive full-split decoder and count.

    cd lean
    lake build

[Palomar metadata](lean/palomar/SparseSeptet/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the mathematical arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
