# Mixture gaps and exact displayed-alignment decoding in MCALIGN2

The manuscript answers the [MCALIGN2 mixture-gap question](../../../questions/mcalign2.1.json) for a fixed divergence time and an explicit common End hazard. Duplicate gap states realize the mixture. The solver sums hidden component labels for a displayed alignment and uses an ordered duration envelope to maximize its resulting weight. The synthetic example exhibits a strict disagreement with hidden-state Viterbi.

- [Manuscript PDF](docs/paper.pdf), [TeX source](docs/paper.tex), and [source scope](docs/SOURCES.md)
- [Displayed-path checks](checks/verify.py), [explicit hidden-state enumeration](checks/independent.py), and [counterexample](checks/counterexample.json)
- [Lean scope](docs/FORMALIZATION.md), [standalone source archive](submission/palomar-submission.tar.gz), and [SHA-256](submission/SHA256SUMS)

Run `python3 checks/verify.py`, `python3 checks/independent.py`, and `python3 checks/mixture.py checks/counterexample.json` from this directory. From `lean`, run `lake build` and `lake env lean scripts/Audit.lean`. The solver accepts rational component parameters and returns an empty trace for a pair of zero support. The [credits](docs/CREDITS.md) record attribution.
