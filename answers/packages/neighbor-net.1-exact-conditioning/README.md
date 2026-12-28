# Exact conditioning and sparse split weighting for NeighborNet

For a fixed circular order on n ≥ 2 taxa, the full NeighborNet design has condition number 2/(1 − cos(π/n)) minus 1 for even n and minus 2 for odd n. A rational gap certificate screens positive and zero weights. The remaining dual system separates into blocks. A block of size k with u unresolved weights costs O(k³ + (1+u)³ 2ᵘ) exact operations to solve, with O(n²) preparation and verification.

This extension treats exact Euclidean conditioning and certified nonnegative least squares for a fixed full order. Bounded blocks give quadratic arithmetic cost. The face search can be exponential without successful screening. Published NeighborNet algorithms address the original efficiency question.

[Paper](docs/paper.pdf) · [Theorem map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Rational solver](checks/blocks.py)

## Fitting weights

Taxa follow the given circular order. The coordinate for each lexicographically ordered pair `i < j` refers to the split whose interval side is `(i,j]`. Supply the pairwise distances in that same order. Use strings or fractions for exact decimal input. A float denotes its exact binary value.

```python
import sys
sys.path.insert(0, "checks")
from blocks import fit
answer = fit(4, [3, 5, 4, 4, 6, 3])
assert answer["gap"] == 0
print(answer["weights"])
```

A nonnegative proposal passed as the last argument can reduce the search. The result includes a gradient, the final objective, and the size and unresolved dimension of each block. Exact arithmetic can be expensive when many weights remain uncertain.

Lean proves the inverse, singular diagonalization, norms, condition numbers, existence and optimality, stability, both screens, signed elimination conditions, face existence and uniqueness, block assembly and exact recovery. The manuscript derives the sparse Gram construction, Schur elimination and arithmetic costs. The rational code and floating point experiments are separate executable checks.

The [coordinate descent experiment](research/README.md) compares numerical iterations on synthetic data. Its stopping criterion differs from exact face recovery.
