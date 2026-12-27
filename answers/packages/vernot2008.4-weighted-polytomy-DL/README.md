# Exact duplication and loss distributions for weighted polytomy resolutions

A nonuniform split law yields an exact distribution of binary LCA duplication and loss counts. Every species split contributes a local cost. Conditional independence of the two child refinements permits subset dynamic programming. The manuscript identifies the published DLCoal and DLCpar methods that answer the binary ILS part of the original proposal. [Vernot et al. (2008), §§2, 8, pp. 985, 1003](https://doi.org/10.1089/cmb.2008.0092)

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact reference solver](code/weighted_dl.py) and [verifier](checks/verify.py). Run `python -B checks/verify.py` from the package root. The verifier compares weighted distributions with direct binary LCA enumeration and coalescent split weights with exact merger histories.
- [Lean proofs](lean/WeightedPolytomy/Main.lean) cover split crossings, the loss offset, score monomials, mixture mass and the four-lineage weights. The tree recurrence and its complexity have manuscript proofs.
- [Standalone Palomar archive](submission.zip) and [SHA-256 checksum](SHA256SUMS).

The code assumes a binary gene tree and a fixed species scaffold. It permits independent, nonuniform Markov branching laws within polytomies. The stated time bound is for the LCA distribution. The paper describes the distinct parameters and scope of a conditional DLCoal mixture. The-Anh Vu-Le directed the research, and OpenAI Codex assisted with source review, derivation, code, verification and Lean proofs.
