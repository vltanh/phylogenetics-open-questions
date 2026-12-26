# Why matching the RECCS profile can miss random-walk characteristic time

This partial answer to [`vule2025-ec-sbm.1`](../../../questions/vule2025-ec-sbm.1.json) gives connected fixed-degree graph pairs with identical RECCS inputs and a sharp order-$N^2$ separation in characteristic time. The two graphs have identical labeled block degrees and between-block edges. All induced blocks have the same edge connectivity, and both full graphs are non-bipartite and triangle-free. The same observed inputs cannot support a uniform multiplicative guarantee better than order $N$ at success probability above one half along these examples.

- [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source and prior-work audit](docs/SOURCES.md)
- [Construction and spectrum checks](checks/verify.py), runnable with Python 3
- [Lean statements](lean/ReccsSpectralProfile/Main.lean) and [Palomar metadata](lean/palomar/ReccsSpectralProfile/formalization.yaml)
- [Standalone Palomar source archive](palomar-reccs-spectral-profile.tar.gz)

The draft gives a Rayleigh-quotient diagnostic for individual graph changes. It does not attribute the errors observed on the original benchmark to any specific RECCS stage, and it does not identify the evaluation-code revision used for the original figure.

## Fixed multiplicative accuracy

At any fixed factor greater than one, a randomized predictor based on the
profile has optimal worst-case success probability of order $1/\log N$
on connected five-regular graphs along the sizes in Theorem 6.
Different aspect ratios of tori on the same labels give disjoint success
intervals. Uniform guesses on a geometric grid attain the matching order.

## Proof coverage

Run `lake build` from `lean/`. The common-law additive and multiplicative
bounds, the midpoint and threshold cases, the finite probability packing
bound and the Rayleigh comparisons pass the Lean axiom audit. The graph
constructions, spectral formulas and fixed-degree bounds contain unfinished
proofs. The aspect ratios and the matching grid strategy are manuscript
arguments. The original experiment's error attribution remains open.
