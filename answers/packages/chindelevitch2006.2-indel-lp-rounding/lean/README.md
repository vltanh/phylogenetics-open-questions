# Approximation bounds for the indel-parsimony linear relaxation

The project includes the printed-rows obstruction, the finite threshold guarantee, and the charging inequalities in Lean. The manuscript and declaration map are in the standalone archive under docs.

    lake build
    lake env lean scripts/Audit.lean

From the standalone root, run the exact replay and archive verification. The independent LP replay uses SciPy 1.18.1.

    python checks/verify.py
    python checks/oracle.py
    python checks/package_submission.py --check
