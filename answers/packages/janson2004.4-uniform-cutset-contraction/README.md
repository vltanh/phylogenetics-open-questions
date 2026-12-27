# A periodic-tree counterexample to uniform boundary noise

Fix the strictly positive five-state Potts channel with nontrivial eigenvalue $1/\sqrt{2}$. For every fixed positive boundary signal, a periodic binary-unary tree has branching number below two and retains root information on every finite antichain. The period depends on the chosen signal. [Janson and Mossel, Discussion, p. 2635](https://doi.org/10.1214/009117904000000153)

The proof bounds the two-child variance gain for distinct symmetric inputs at a common variance and controls their fourth moments. A phase-dependent output garbling compensates for each unary level. The finite cutset can meet the branches at different depths.

[Manuscript (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean scope](LEAN.md) · [Standalone archive](palomar-source.zip) · [SHA-256](palomar-source.zip.sha256)

Run `python checks/verify.py` for exact moment and covariance checks, reset and erasure compositions, finite cutset views and phase inequalities.
