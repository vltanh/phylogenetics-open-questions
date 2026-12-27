# Exact sampling and normalization for tropical radial tree laws

The manuscript gives explicit non-uniform laws on palm tree space by using a tropical radial kernel with specified reference volumes. It derives the rooted star normalizer and a finite gamma-mixture envelope for arbitrary centers. It also gives an exact angular sampler on the full unrooted distance quotient.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

The standard-library reference accepts JSON with a leaf count of at least three, a positive scale and power, and an optional center specified in lexicographic leaf-pair order. The rooted mode accepts ranked-gap and quotient Euclidean reference volume. The full unrooted mode uses quotient Euclidean volume and enumerates topologies, so it is intended for small leaf sets. Samples are quotient representatives with largest coordinate zero. The sampler uses floating-point weights and pseudorandom draws.

```bash
python code/sample.py examples/equidistant-centered.json
python code/sample.py examples/unrooted-quotient.json
python checks/verify.py
```

Lean verifies domination by the radial envelope, the rejection density identity and the unrooted coordinate bounds. The radial integrals, Euclidean Jacobian and weighted history recurrence are in the manuscript.
