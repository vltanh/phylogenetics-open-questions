# Fixed-locus inconsistency of MP-EST with a known outgroup

This package addresses [chou2015.4](../../../questions/chou2015.4.json). For every positive length bound, one four-species model makes the standard exact ASTRAL, NJst and outgroup-rooted MP-EST objectives converge to an incorrect relationship under exact per-locus CFN likelihood with uniform ties. It works for any deterministic mixture of lengths up to the bound. The paper also gives a sharp error tolerance in terms of the true quartet margin.

- [Draft manuscript (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior-work audit](docs/SOURCES.md)
- [Lean definitions](lean/ShortLocusSummary/Defs.lean), [statements](lean/ShortLocusSummary/Main.lean) and [Palomar registration draft](lean/palomar/ShortLocusSummary/formalization.yaml)
- [Finite arithmetic and source-alignment checks](checks/verify.py), runnable with Python 3

The standalone Lean project is rooted at **lean/**. Its pinned toolchain, lockfile, Challenge, Solution and Comparator targets require no imports from the surrounding repository. Nine mathematical proofs remain open in the Lean code, with matching placeholders in Challenge. Solution refers to the local draft theorems. Compilation, kernel verification and Comparator replay were deferred.

The Lean draft gives the exact finite CFN and ML rules, quartet and rooted pseudolikelihood objectives, bounds for the coalescent conditional-window representation and independent samples, and the sharp categorical error threshold. The rooted tree realization with positive population parameters and the existence of the conditional genealogical law are justified in the paper. The Lean window interface exposes the conditional distribution of delays and the arbitrary failure law. It does not build the Kingman genealogy process from first principles.

Chou and coauthors posed the question. Roch, Nute and Warnow proved the underlying CFN bias and unrooted inconsistency. Liu and coauthors supplied the MP-EST and NJst objectives. The-Anh Vu-Le directed the work. OpenAI Codex developed the rooted and varying-length extensions and prepared the manuscript and Lean drafts.
