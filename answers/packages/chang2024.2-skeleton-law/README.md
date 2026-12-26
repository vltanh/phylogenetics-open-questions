# A Poisson law for the component skeleton of a reticulation-visible network

For a uniform binary reticulation-visible network with $n$ labelled leaves the normalized skeleton defect converges to a Poisson law. The total count is asymptotic to $e^{B-A}n! A_{n-1}$, with integral constants and a polynomial recurrence for the relaxed word count. Each fixed defect has an explicit limiting share. With high probability every skeleton tree vertex has at most two nonreticulation children.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/chang2024.2.json) · [Source comparison](../chang2024.2-weighted-skeleton/README.md)

## Counting

The initial port of each pair opens a choice. The closing port selects an available opening. A delimiter may appear only if enough pairs have closed. Multiplication and differentiation track these choices using the current open count as polynomial degree. The relaxed calculation ignores whether an opening and its partner share a block. The integral correction accounts for that event and whether the component below it is empty.

Run `python3 -B kernel.py` to evaluate the constants by numerical quadrature and `python3 -B check.py` to compare the scalar recurrence with direct matched words, the sector totals with [Table 1](https://arxiv.org/pdf/2611.32460v1#page=53), and the rational estimates with Corollary 7.5. The checks use the Python standard library. Decimal estimates are numerical approximations.

## Proof map

Lean proves the relative equivalent and Poisson probabilities for finite profile laws satisfying the exact refinement identity and explicit bounds on excluded blocks, exceptional rows, local errors and integrated intensities. The manuscript establishes the word representation, interior and boundary estimates and evaluation of the intensities using the preprint. The graph interpretation and numerical quadrature are outside Lean.

The [model](lean/SkeletonLaw/Model.lean) uses a row for a word profile with partitions. The block outcomes carry a repeat count and a conditional likelihood ratio. The identity `bridge` corresponds to the generating function in Section 2. The hypotheses `controls` express the error estimates in Section 5 for every positive tolerance. For the preprint, `compare` and `defectTail` use the comparison and exponential moment assumptions in the [source notes](../chang2024.2-weighted-skeleton/README.md).

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/SkeletonLaw/Solution.lean). The [Challenge](lean/palomar/SkeletonLaw/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `SkeletonLawChallenge` | Manuscript or source |
|---|---|
| `relocation` | Section 4, relocation and the boundary |
| `fixedRoot` | Section 4, relocation and the boundary |
| `escape` | Section 4, relocation and the boundary |
| `early` | Section 4, relocation and the boundary |
| `late` | Section 4, relocation and the boundary |
| `balance` | Section 2 and preprint Lemma 5.2, degree balance |
| `localWeight` | Section 2, single repeated port |
| `intensity` | Section 5, change of variables |
| `optIdentity` | Section 3, path tilt |
| `tangent` | Section 3, path tilt |
| `margin` | Section 5, internal pair events |
| `counts` | Section 5, internal pair events |
| `repeats` | Section 5, internal pair events |
| `point` | Section 5, internal pair events |
| `deviation` | Section 5, conditional block averages |
| `swap` | Section 5, conditional block averages |
| `lin` | Section 5, conditional block averages |
| `blockMean` | Section 5, conditional block averages |
| `oneStep` | Section 5, exponential product bound |
| `prodBound` | Section 5, exponential product bound |
| `expGap` | Section 5, exponential product bound |
| `constant` | Section 5, truncation and exceptional rows |
| `factorBounds` | Section 5, truncation and exceptional rows |
| `omitRisk` | Section 5, truncation and exceptional rows |
| `transfer` | Section 5, truncation and exceptional rows |
| `transform` | Section 5, generating function and coefficient bounds |
| `recovery` | Section 5, generating function and coefficient bounds |
| `targetBound` | Section 5, generating function and coefficient bounds |
| `coefficients` | Section 5, coefficient recovery |
| `total` | Theorem 1, total and fixed sectors |
| `sector` | Theorem 1, total and fixed sectors |
| `poisson` | Theorem 1, total and fixed sectors |
| `relative` | Theorem 1, total and fixed sectors |
| `defectTail` | Preprint Theorem 7.6, tail from moment |
| `compare` | Preprint Corollary 7.5, maximal fraction |
| `productComparison` | Section 2 and preprint Lemma 7.3, comparison at unit activity |
| `changeLaw` | Section 3, transfer of concentration |
| `predictable` | Section 3, transfer of concentration |
