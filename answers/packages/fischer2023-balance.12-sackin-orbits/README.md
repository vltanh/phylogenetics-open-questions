# Counting binary trees with minimum Sackin index

**Claimed for fischer2023-balance.12.** The number of unlabelled, unordered binary minimizers on any positive number of leaves is a finite sum of binomial coefficients with explicit coefficients. The height enters only through those binomial coefficients. For a fixed distance from a power of two, the formulas give the entire column, including the first three nontrivial columns conjectured in OEIS A299037. The same count applies to binary trees maximizing the B₂ index in fischer2023-balance.19. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

Fischer characterized the minimizers and gave a leaf-count recursion in Theorems 2 and 3. Chapter 5 of the survey records the question on page 49. The finite sum uses marked leaves, their pairwise branching depths, and finite-group orbit counting. [Fischer (2021)](https://doi.org/10.1007/s00026-021-00539-2) · [Survey chapter](https://doi.org/10.1007/978-3-031-39800-1_5) · [A299037](https://oeis.org/A299037)

Run `python3 checks/count.py 1027` from this directory to count minimizers. This example has 45.

## Lean and Palomar

Lean verifies the characterization of Sackin minimizers by their two possible leaf depths, the reconstruction by marked leaves, uniqueness at powers of two, complement symmetry, and the branching-depth rule on three distinct leaf positions. The finite-difference theorem assumes the binomial expansion. The manuscript proves the passage to mark orbits, the Burnside formula and its degree, the column and row-sum identities, and the evaluator's arithmetic complexity.

```sh
cd lean
lake build
```

[Extremal proofs](lean/SackinOrbits/Results.lean) · [Marked reconstruction](lean/SackinOrbits/Marking.lean) · [Branching depths and differences](lean/SackinOrbits/Depths.lean) · [Palomar metadata](lean/palomar/SackinOrbits/formalization.yaml) · [Standalone archive](submission.zip)
