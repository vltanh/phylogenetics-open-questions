# Verification

Run `python -B checks/verify.py` and compare with [results.json](checks/results.json).

The sample-space check enumerates all 46,233 ordered uniform leaf-splitting histories from two through nine leaves and compares their count histograms with the root-split recurrence. It checks 65 exact full and truncated covariance-rank cases, 390 redundant-coordinate scores, 365 attained p-values, and the 1,296 equally weighted histories underlying the four-leaf, three-simulation rank experiment. Direct support moments agree with conditional root-split moments on the enumerated sizes. The balanced four-leaf score is 2 with p-value 1/3. The CLI exact and sampled modes were exercised on its JSON representation.

The TeX draft was compiled to PDF. Palomar schema, Challenge/Solution signatures, immutable dependency revisions, archive checksum, deterministic rebuild and extracted verifier replay were checked. Lean and Comparator were deferred. Each of Challenge and Solution has nine placeholders. The Solution statements cover the size-potential characterization, covariance ranks, fixed-projection limit, null normalization, the count recurrence and conservative exact tails. The moving-cutoff regimes and randomized or sampled calibration arguments are in the manuscript.
