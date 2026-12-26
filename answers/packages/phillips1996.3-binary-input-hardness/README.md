# Asymmetric median consensus is NP-hard for three binary input trees

Answer to [phillips1996.3](../../../questions/phillips1996.3.json), the fixed-number binary input question of Phillips and Warnow (1996), Section 9, p. 334.

Asymmetric median optimization is NP-hard and its value-threshold problem is NP-complete for every fixed k at least three, even for distinct fully resolved input trees on the same taxa. Phillips and Warnow's polynomial algorithm for at most two inputs gives the other side of the dichotomy. The reduction computes the optimum exactly as a known anchor value plus a graph independence number, using the original AMT objective that excludes unanimous splits. The same reduction rules out a polynomial-time approximation scheme for this objective unless P = NP.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py), run with `python3 checks/verify.py`
- [Lean definitions](lean/BinaryMedian/Defs.lean) and [proofs](lean/BinaryMedian/Main.lean)
- [Standalone Palomar source](submission.zip) and [SHA-256](submission.zip.sha256)

The pinned Lean build checks binary clade compatibility, subdivision rounding and extension, strict normalization, and the exact median value with independent-set recovery for a realized profile. The manuscript supplies the labelled graph and binary-profile constructions, NP membership, and the approximation reduction.

    (cd lean && lake build && lake env lean scripts/Audit.lean)
    sha256sum -c MANIFEST.sha256
