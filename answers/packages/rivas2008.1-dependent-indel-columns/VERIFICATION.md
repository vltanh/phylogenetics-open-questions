# Checks and proof status

Run the following with Python 3.10 or later. The verifier uses rational
arithmetic from the standard library and synthetic one- and two-letter data.

    python -B checks/verify.py

It compares pruning with 540 exhaustive vertex-assignment sums. It checks
585 words against the native pairwise equations, 216 root-length
coefficients for different insertion parameters and 39 exact truncated
fibres against explicit latent path and column enumeration, with the
truncation error bounded against the exact closure in each case. It also
computes the two-column matrix ranks for one through five persistent edges
with and without observing the anchor. [Recorded results](checks/results.json)

The paper was typeset from the included TeX. Eight identical theorem
signatures appear in Challenge and Solution. Seven have unfinished proofs
in Solution. Lean and Comparator execution are deferred. The coverage and
scope of the draft declarations are described in the corresponding Palomar
metadata. No machine or independent mathematical assessment is claimed by
the catalogue entry.
