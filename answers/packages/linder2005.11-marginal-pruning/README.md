# Exact integrated tree likelihoods by pruning sequence states

A partial answer to linder2005.11. For a fixed topology and alignment,
draw each branch length independently and share it across all sites.
The draft computes the alignment likelihood integrated over these
draws using whole-sequence branch transitions and scalar Laplace
moments. The algorithm is polynomial in the alignment length and
tree size at fixed alphabet size and number of distinct columns.
For CFN, JC69 and K2P with rational exponential rates it is exact
with polynomial bit cost in that regime. Approximate moments give
a deterministic absolute likelihood error bound by summing the
maximum moment errors across branches.

The [TeX](docs/paper.tex) and [PDF](docs/paper.pdf) distinguish this
shared-length model from no-common-mechanism integration and identify
the exact Fourment et al. JC69 benchmark special case. The general
model-parameter distribution in the original question remains broader
than the computational guarantees here.

Run the checker at checks/verify.py to compare exact spectrum and histogram
calculations with direct finite-prior integration and direct
polynomial integration. The same check exercises clipping bounds.

The [standalone Palomar source archive](submission.zip) includes the
pinned Lake project, Challenge, Solution, Comparator, manuscript and
checks. Lean compilation and Comparator were deferred. See the
[proof inventory](docs/REPORT.md) and [credits](docs/CREDITS.md).
