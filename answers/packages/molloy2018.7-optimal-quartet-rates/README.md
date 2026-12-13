# An optimal mutation rate for a short species quartet under the coalescent

This draft partially answers [molloy2018.7](../../../questions/molloy2018.7.json). It considers a balanced four-species tree under the multispecies coalescent, with constant population size and binary symmetric mutation. With one unascertained site per locus, the exact topology error exponent increases from zero at highly conserved rates and vanishes again as the rate goes to infinity. A closed-form coefficient for short internal edges has a unique maximizing rate, which decreases with the age of the sister divergences.

For any fixed number of linked sites per locus, the optimal error exponent vanishes at both rate extremes and scales quadratically in the internal edge length on compact positive rate intervals. The draft gives a separate exact benchmark for known coalescence times. Empirical marker choice, the behavior of gene-tree pipelines, and the exact optimum for more than one linked site remain open.

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and earlier work](docs/SOURCES.md)
- [Lean statements](lean/OptimalQuartetRates/Main.lean) and [standalone Palomar source](palomar-optimal-quartet-rates.tar.gz)

Run `python checks/verify.py` to check all pattern probabilities against a full coalescent event recursion and reproduce the rate profiles. The archive includes the pinned Lean and Mathlib configuration, Challenge and Solution sources, Comparator configuration and v0.4 metadata. Eleven Lean proof obligations are unfinished. The coalescent model, testing reductions and linked-site limit arguments are manuscript bridges. Lean and Comparator compilation were deferred.

Erin K. Molloy and Tandy Warnow posed the question. The-Anh Vu-Le directed this work. OpenAI Codex (GPT-6.2) assisted with the mathematical draft, finite checks and Lean statements.
