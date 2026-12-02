# Shared environmental responses and identification of Brownian phylogenies

This draft answers [cavallisforza1967.2](../../../questions/cavallisforza1967.2.json), from the Discussion on p. 568. A shared random environmental response can correlate changes on distinct branches of the Gaussian model. A common-pull Ornstein–Uhlenbeck version also makes the expected difference between lineages with the same optimum decay exponentially.

The covariance admits a linear feasibility test for every candidate clock topology and a separate test for ambiguity between two specified topologies. Diagonal contrasts identify the tree and effective lengths under the stated kernel condition, which holds for every single nonnegative exposure profile. Two distinct quartet topologies can share the exact Gaussian law with the same known exposure design and height.

- [Draft paper (TeX)](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact verification script](checks/verify.py) and [results](checks/results.json). The script enumerates all rooted binary topologies on two through six tips, checks 12,828 single-exposure cases, and verifies 18 strictly positive quartet examples with rational parameters.
- [Draft Lean definitions](lean/SharedSelection/Defs.lean) and [theorem statements](lean/SharedSelection/Main.lean). The eight proofs use explicit placeholders. Proposition 1 is represented by its covariance identity and Proposition 2 by the strictly increasing effective time map. The formal draft treats these as deterministic identities and leaves Gaussian laws and stochastic integrals to the manuscript. The clock and feasible-length hypotheses for the identification and collision statements match the paper. Lean and Comparator checks were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The archive includes the exact Lean toolchain, Mathlib revision, package manifest, challenge and solution skeletons, and manuscript. The solution contains the same eight unfinished proofs.

Cavalli-Sforza and Edwards formulated the question and supplied the baseline model. The-Anh Vu-Le directed the research. OpenAI Codex developed the specialization, proofs, checks, and Lean draft.
