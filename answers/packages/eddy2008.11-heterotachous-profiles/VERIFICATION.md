# Verification

Use Python 3.10 or later with the standard library.

    python -B checks/verify.py

The verifier enumerates 1,364 exact binary words and compares the
results with the count-compressed score distributions. It checks an
exact ranking example with two null windows including all possible
ties, ten log-ratio expectation identities and bounds, and
twofold-time extrapolation from closer synthetic observations.
The larger illustrative ranking probabilities are calculated from
the exact score distribution using 100-digit working precision.
[Recorded results](checks/results.json)

The PDF is built from the included TeX. Challenge and Solution have
seven matching statements and seven unfinished proof bodies.
Lean and Comparator execution were deferred. The proof covers
the asymptotic threshold and normal transition, while the verifier
checks the finite distributions used to illustrate them.
