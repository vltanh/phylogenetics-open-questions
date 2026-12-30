# Calibrating pairwise tree distances in Bayesian concordance analysis

This draft addresses `ane2007.6`. It characterizes distance laws compatible with finite and infinite exchangeability on a finite topology base. For half-Robinson–Foulds distance, the prior can attain any admissible probability of one nearest-neighbor interchange while retaining a uniform topology marginal and distinguishing distance one from true concordance.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](docs/SOURCES.md)
- [Sparse likelihood implementation](checks/distance_prior.py) and [exact synthetic checks](checks/verify.py) and [independent replay](checks/review.py)
- [Lean statement scope](docs/FORMALIZATION.md)
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py` and `python -B checks/review.py` with Python 3.10 or newer. The implementation uses valid unrooted binary topology split sets, represented by masks on the side excluding taxon 0. Provide exact nonnegative sparse locus likelihoods and a target nearest-distance probability between zero and two thirds. Omitted entries are treated as structural zeros. For two distinct locus indices with positive total evidence, the implementation returns that evidence and the posterior probability that the two topologies differ. The topology space contains at least four labelled tips.

Cécile Ané, Bret Larget, David A. Baum, Stacey D. Smith and Antonis Rokas posed the question. The-Anh Vu-Le directed the work.
