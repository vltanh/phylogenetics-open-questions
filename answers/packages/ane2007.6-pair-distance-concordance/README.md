# Calibrating pairwise tree distances in Bayesian concordance analysis

This draft addresses `ane2007.6`. It characterizes distance laws compatible with finite and infinite exchangeability on a finite topology base. For half-Robinson–Foulds distance, the prior can attain any admissible probability of one nearest-neighbor interchange while retaining a uniform topology marginal and distinguishing distance one from true concordance.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](docs/SOURCES.md)
- [Sparse likelihood implementation](checks/distance_prior.py) and [exact synthetic checks](checks/verify.py)
- [Draft Lean alignment](docs/FORMALIZATION.md)
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py` with Python 3.10 or newer. The implementation uses valid unrooted binary topology split sets, represented by masks on the side excluding taxon 0. Provide exact nonnegative sparse locus likelihoods and a target nearest-distance probability between zero and two thirds. Omitted entries are treated as structural zeros. The implementation returns the evidence and posterior probability of distinct topologies for a specified pair of loci.

Cécile Ané, Bret Larget, David A. Baum, Stacey D. Smith and Antonis Rokas posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proofs, implementation, synthetic checks and draft Lean statements.
