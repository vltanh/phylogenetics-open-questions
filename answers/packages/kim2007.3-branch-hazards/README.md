# Nonlinear branch probabilities for Indelign

This draft addresses [kim2007.3](../../../questions/kim2007.3.json).
It replaces the linear insertion and deletion probabilities by
(p(t)=1-e^{-ct}) at the same eligible Indelign decisions, and
fits each rate using the completed annotation across all
branches. Exact arithmetic certifies a rate bracket and can
give a nondecreasing likelihood update.

The paper also distinguishes the decision model from a
composable sequence kernel. A fixed positive insertion-length
law obstructs composition in the pure-insertion widget family.
A time-dependent geometric conditional length law gives the
exact pure unit-birth kernel, and single-residue pure deletion
composes with exponential survival.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

Run `python3 checks/verify.py` for the independent synthetic
checks. The [standalone Palomar archive](submission/kim2007.3-branch-hazards-palomar.zip)
includes pinned Lean and Mathlib with fourteen unfinished proof
targets. Lean and Comparator compilation are deferred.
