# Random-local BioNJ with exact output frequencies and a quartet guard

The decoder applies Zhang and Sun's random-start reciprocal row minima to Gascuel's BioNJ reduction. It also implements the source NJ reduction. Exact conditional topology and split frequencies measure sensitivity to the search seeds. A sharp false-join bound on positive additive trees shows that a false split can have frequency tending to one. A quartet guard recovers the true topology for every seed sequence under a uniform distance error less than half the shortest internal edge length.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and primary literature audit](SOURCE_AUDIT.md)
- [Draft Lean targets](lean/LocalBioNJ/Main.lean)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 -B checks/verify.py` for the synthetic tests. To use the decoder, pipe JSON to `python3 checks/solve.py`. Supply `labels` and `distances` as triples `[label_a, label_b, "rational distance"]`. Optional `variances` uses the same triple format and defaults to the distance matrix. Use `method` equal to `bionj` or `nj`, with BioNJ as the default. With `quartet_margin` set to zero, the quartet guard uses strict quartet comparisons. Set it to four times a supplied error bound for a run-level certificate when every join passes. Omit it for the raw reciprocal rule. Set `runs` to a positive number and optionally `seed` for sampled frequencies. The default evaluates exact frequencies. Each output lists the topology by canonical split sides, whether every step used the guard, and the frequency of that outcome. Add the corresponding topology frequencies to obtain a split frequency.

The eight Lean targets have explicit unfinished proofs. Lean and Comparator compilation were deferred. The Lake manifest pins dependencies.
