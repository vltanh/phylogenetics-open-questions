# Why matching the RECCS profile can miss random-walk characteristic time

This partial answer to [`vule2025-ec-sbm.1`](../../../questions/vule2025-ec-sbm.1.json) gives connected fixed-degree graph pairs with identical RECCS inputs and a sharp order-$N^2$ separation in characteristic time. The two graphs have identical labeled block degrees and between-block edges. All induced blocks have the same edge connectivity, and both full graphs are non-bipartite and triangle-free. The same observed inputs cannot support a uniform multiplicative guarantee better than order $N$ at success probability above one half along these examples.

- [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source and prior-work audit](docs/SOURCES.md)
- [Construction and spectrum checks](checks/verify.py), runnable with Python 3
- [Lean statements](lean/ReccsSpectralProfile/Main.lean) and [Palomar metadata](lean/palomar/ReccsSpectralProfile/formalization.yaml)
- [Standalone Palomar source archive](palomar-reccs-spectral-profile.tar.gz)

The draft gives a Rayleigh-quotient diagnostic for individual graph changes. It does not attribute the errors observed on the original benchmark to any specific RECCS stage, and it does not identify the evaluation-code revision used for the original figure.

The standalone project in `lean/` pins Lean and Mathlib. Nine theorem obligations remain unfinished. The finite graph constructions, links to the LPS theorem, Fourier spectra and Rayleigh-quotient arguments still need formal proofs. Lean compilation and Comparator replay were deferred.

The-Anh Vu-Le, Lahari Anne, George Chacko, and Tandy Warnow posed the question. The manuscript credits the RECCS and spectral sources. The-Anh Vu-Le directed this contribution. OpenAI Codex with GPT-6.2 prepared the manuscript, finite checks and Lean draft.
