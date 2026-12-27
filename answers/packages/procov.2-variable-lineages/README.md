# Rooted covarion likelihood with lineage-specific variable-site proportions

The model distinguishes eligibility to vary from a site’s transient ON or OFF state. It supports lineage-specific rate generators, character-preserving membership pulses and shared site flags for correlated changes. It computes likelihoods for supplied rooted trees and parameters using small spectral blocks, with stationary PROCOV as a special case. [PROCOV, Discussion p. 11](https://doi.org/10.1186/1471-2148-9-225) · [LineageSpecificSeqgen, Implementation and examples](https://doi.org/10.1186/1471-2148-8-317)

The manuscript derives the expected substitution count under nonstationary hidden rates and calibrates prescribed endpoint class proportions. Joint parameter inference and integration into the original PROCOV topology search remain open.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Likelihood implementation](checks/covarion.py) and [numerical replay](checks/verify.py), with dense likelihood, stationary-mixture, marginal-calibration, shared-flag and deep-tree checks
- [Lean statements](lean/palomar/VariableCovarion/Challenge.lean), [Lean proofs](lean/VariableCovarion/Results.lean) and the [exponential projection proof](lean/VariableCovarion/Exponential.lean)
- [Standalone Lean source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run the numerical replay with Python 3.14 and the pinned dependencies.

    python3 -m pip install -r checks/requirements.txt
    OPENBLAS_NUM_THREADS=1 python3 checks/verify.py

Run the Lean build and axiom audit from the Lean directory.

    lake build
    lake env lean scripts/Audit.lean

For the stationary implementation correspondence, PROCOV 2.0 constructs the mode blocks in `diagonalizeMatrix`, builds the dense transition in `rtop`, and applies it in `likenode.c`. The author's source archive has SHA-256 `d73180c3f5a3344f994cfd54ad94ca626f625f91fa02925e14e54661309c5c9f`. [PROCOV 2.0 source](https://www.mathstat.dal.ca/~hcwang/Procov/v2.0src/procov_2.0.tar.gz)
