# Verification

Use Python 3.10 or later with the standard library.

    python -B checks/verify.py

The verifier compares binary enumeration with the distributions compressed by block counts. It checks ties, likelihood identities, training against endpoint samples and extrapolation to a longer branch. The illustrative probabilities use high precision arithmetic.

[Recorded results](checks/results.json)

The asymptotic search and transition arguments are in the paper. The Lean model separates the exact clock identity from the random training estimator.
