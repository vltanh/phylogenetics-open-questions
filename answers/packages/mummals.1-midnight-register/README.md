# Limits of residue-pair recall at low identity

This draft addresses [mummals.1](../../../questions/mummals.1.json).
Under a specified model with a hidden common-core offset, low
identity alone gives no positive uniform guarantee for ancestral
residue-pair recall. With two input rows, the optimal expected
recall is the maximum posterior probability of an offset. A
finite-time bound gives a 20-letter example with expected recall
below 0.217, conditioned on all reference pair identities being
below 15%.

Published PROMALS and PROMALS3D gains are recorded against their
actual benchmarks and inputs. The bound concerns
synthetic ancestral correspondences.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

Run `python3 checks/verify.py` for the independent checks. The
[standalone Palomar archive](submission/mummals.1-midnight-register-palomar.zip)
includes pinned Lean and Mathlib and twelve unfinished proof
targets. Lean and Comparator compilation are deferred.
