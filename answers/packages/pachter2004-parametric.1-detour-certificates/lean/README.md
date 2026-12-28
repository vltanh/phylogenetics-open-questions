# Alignment detours certify pair-HMM inference functions

The Lean project gives the path-splicing, separation, summary-ordering and coordinate-potential results listed in the companion manuscript's declaration map.

    lake build
    lake env lean scripts/Audit.lean

From the archive root, run the independent and exact executable replays with Python 3. The LP oracle uses SciPy 1.18.1.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check
