# Verification

Run from this package directory with Python 3.10 or newer.

```sh
python checks/verify.py
python checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The tests independently enumerate 1,832 unordered rooted binary shapes from two through 13 leaves. They check 44 exact rational ranks for clade, daughter, balance and joint feature tables, and 125 explicit unit contrast witnesses. Integer-flow solutions are generated descending from size (n) and compared with profile vectors from direct shape enumeration. The 1,674 distinct integral profiles are also reconstructed by the reference using an ascending pool of subtrees. For 36 fractional flows the verifier sums exact random-split probabilities over all shapes and recovers the original expected daughter counts. It checks 144 coefficient-conversion tests using independent rank comparisons and 1,832 direct toll renormalizations. The expected counters are in [results.json](checks/results.json).

The Lean model uses binary terms and symmetric daughter counts. Its nine statements cover telescope and kernel, padded-fork unit witnesses, integer and convex realization, the quadratic Colless identity, the fixed and all-size intersections, and exact all-size equality with one clade toll. The paper proves the rank corollaries and the executable algorithm bounds. Challenge and Solution statements match as source text. Nine Solution proofs are unfinished, and Lean and Comparator compilation were deferred.
