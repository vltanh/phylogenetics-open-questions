# The general Markov plus invariable-sites ideal on a resolved quartet

The Lean project gives matrix and ideal identities for the resolved-quartet argument. The manuscript and declaration map are in the standalone archive under docs.

    lake build
    lake env lean scripts/Audit.lean

From the archive root, the executable checks run with Python 3. The independent oracle uses SymPy 1.14.0.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check
