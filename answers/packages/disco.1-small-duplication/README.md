# A small-duplication consistency guarantee for ASTRAL-DISCO

This partial answer to [`disco.1`](../../../questions/disco.1.json) gives an explicit positive interval of duplication rates with ASTRAL-DISCO consistency at every fixed finite loss rate. It assumes exact gene topologies, a fixed binary species tree with positive internal quartet lengths, independent DLCoal families, and exact quartet-score maximization. It also gives a finite-locus error bound and an exact five-copy example in which DISCO pruning with correct tags changes the quartet distribution.

- [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source and prior-work audit](docs/SOURCES.md)
- [Exact five-copy enumeration and rate check](checks/verify.py), runnable with Python 3
- [Lean statements](lean/DiscoSmallDuplication/Main.lean) and [Palomar metadata](lean/palomar/DiscoSmallDuplication/formalization.yaml)
- [Standalone Palomar source archive](palomar-disco-small-duplication.tar.gz)

The witness shows a gap in the sampling argument of Hakim, Ratul and Bayzid's oracle-tagged consistency proof. Unrestricted DLCoal consistency remains unresolved here. The ASTRAL-Pro branch has its own [restricted result](https://github.com/vltanh/phylogenetics-open-questions/pull/1195) and [oracle-tagging conjecture](https://doi.org/10.64898/2026.01.20.700722).

The standalone project in `lean/` pins Lean and Mathlib. Eight theorem obligations in its main module remain unfinished. The statements cover the counting, coupling inequalities, positive rate threshold, finite-score risk, exact comparisons and the witness. The code does not construct the DLCoal probability law or connect the biological genealogy and candidate-split coverage to the abstract interfaces. Lean compilation and Comparator replay are deferred.

James Willson, Mrinmoy Saha Roddur, Baqiao Liu, Paul Zaharias, and Tandy Warnow posed the question and introduced DISCO. The-Anh Vu-Le directed this project contribution. OpenAI Codex with GPT-6.2 developed the draft manuscript, executable check and Lean statements.
