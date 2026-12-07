# A leaf-conditioned Markov chain for the TKF91 star alignment posterior

The Lean project covers branch-family summation, marked letter consumption and the countable-state independence sampler.

    lake build
    lake env lean scripts/Audit.lean

From the archive root, run the synthetic checks with Python 3.

    python checks/verify.py
    python checks/marked_oracle.py
    python checks/package.py --check
