# Exact conditioning and sparse split weighting for NeighborNet

For a fixed circular order on n ≥ 2 taxa, the full NeighborNet design has condition number 2/(1 − cos(π/n)) minus 1 for even n and minus 2 for odd n. A rational gap certificate screens positive and zero weights. The remaining dual system separates into blocks. A block of size k with u unresolved weights costs O(k³ + (1+u)³ 2ᵘ) exact operations to solve, with O(n²) preparation and verification.

This extension treats exact Euclidean conditioning and certified nonnegative least squares for a fixed full order. Bounded blocks give quadratic arithmetic cost. The face search can be exponential without successful screening. Published NeighborNet algorithms address the original efficiency question.

[Paper](../../../answers/packages/neighbor-net.1-exact-conditioning/docs/paper.pdf) · [Proof map](../../../answers/packages/neighbor-net.1-exact-conditioning/docs/FORMALIZATION.md)
