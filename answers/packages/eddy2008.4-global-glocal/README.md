# Global and glocal score laws in a normalized gapped profile

[Catalogue question eddy2008.4](../../../questions/eddy2008.4.json) asks whether Eddy's Viterbi Gumbel and Forward exponential-tail conjectures extend to global and glocal alignment. A normalized gapped profile gives Gaussian global score fluctuations, Brownian scans for unihit glocal alignment at comparable lengths, and threshold-dependent logarithmic rates. Exponential target growth yields separate large-deviation formulas for the Forward sum and Viterbi maximum. These counterexamples concern unrestricted extensions in the stated regimes.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [primary sources](docs/SOURCES.md)
- [Exact reference](checks/verify.py) and [independent enumeration](checks/independent.py). Run both with Python to check the window formulas, length offsets, finite score distributions and scan bounds on synthetic symbols.
- [Lean coverage](docs/FORMALIZATION.md), [Palomar metadata](lean/palomar/GlobalGlocalOdds/formalization.yaml) and [Comparator configuration](lean/palomar/GlobalGlocalOdds/comparator.json)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)
