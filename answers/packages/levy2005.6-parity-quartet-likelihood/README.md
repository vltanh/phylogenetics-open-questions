# Fourth-order correction for CFN quartet likelihood

This draft addresses levy2005.6. It gives a near-star likelihood approximation from six corrected pair distances and one four-way sign moment. Identical complete triplet margins can yield different globally maximizing CFN quartet topologies. Retaining the four-way moment recovers the exact folded likelihood.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](docs/SOURCES.md)
- [Python implementation](checks/quartet.py) and [synthetic verification](checks/verify.py)
- [Draft Lean alignment](docs/FORMALIZATION.md)
- [Standalone Palomar source archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run python -B checks/verify.py for the exact rational comparisons and the numerical plug-in checks. Run python -B checks/quartet.py INPUT with a JSON array of eight nonnegative integer counts. The first sign is fixed at +1 by folding and the other three signs have lexicographic order with +1 before −1. Reported gains are per-site profile approximations for data near a star.

Levy, Yoshida and Pachter posed the question. Susko derived the one-sided nuisance-adjusted score at a collapsed edge. The-Anh Vu-Le directed the work. OpenAI Codex developed the argument, synthetic implementation, checks and draft Lean statements.
