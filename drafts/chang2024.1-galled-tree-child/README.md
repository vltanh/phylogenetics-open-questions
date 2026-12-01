# Counting galled tree-child networks

**Literature** for `chang2024.1`. Chang, Fuchs and Yu answered the announced enumeration problem. Their Proposition 15 gives exact counts, Theorem 24 gives the leading asymptotic at each fixed reticulation count and Theorem 6 gives the leading asymptotic summed over all reticulation counts. [AofA 2024 paper](https://doi.org/10.4230/LIPIcs.AofA.2024.8)

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/CREDITS.md) and [verification report](docs/REPORT.md)
- [Integer coefficient counter](checks/count.py) and [independent DAG checker](checks/verify.py)
- [Lean definitions](lean/GalledTreeChild/Defs.lean), [targets](lean/GalledTreeChild/Results.lean) and [Palomar source](lean/palomar/GalledTreeChild)

Run `python checks/verify.py` from the package root. The implementation reproduces all ten published totals and independently checks the ten individual reticulation-count cells up to four leaves. Four Lean library theorems remain unfinished and uncompiled.
