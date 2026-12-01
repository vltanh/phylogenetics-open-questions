# When integer grids miss optimal alignment regions

**Partial · gusfield1996.2.** In Gusfield and Stelling's experiment, the 121 integer samples visited the interiors of four of seventeen optimality regions. With no specified probability law, there is no universal reason for integer samples to miss a high fraction. Our result constructs actual pairs of strings for which the missed fraction approaches any prescribed probability in [0,1]. All pairs use the same four letters, the same unit identity substitution matrix, and the original gap-opening and indel parameters. The probability for a specified distribution of naturally occurring proteins under the authors' PAM250 scoring model remains open. [Original study, pp. 487–489](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Gusfield/Gusfield4.pdf#page=8)

## Results

1. Synchronized delimiters between pairs of alternating words realize arbitrary positive integer thresholds for the sum of the two gap penalties. The optimal score and every two-dimensional strip are explicit. The construction works with both ordinary and free end gaps.
2. Independently retaining each internal threshold with probability p gives an exact two-state recurrence for the joint distribution of the numbers of cells and missed interiors. The missed fraction converges to p with exponentially small tails. Every boundary line has integer intercepts throughout this family.
3. For arbitrary integer scoring, let B bound the absolute coefficients of the integral facet normals, including the bounding rectangle. Every two-dimensional cell contains a rational point of common denominator at most 6B². Every uniform grid of scale greater than 6B³ hits every interior. A separate exact scan finds witnesses in the original integer grid of a specified window.

The four-page [manuscript](docs/paper.pdf) gives proofs and discusses existing parametric alignment algorithms and optimal-region constructions. [Editable source](docs/paper.tex)

## Reproduce

From this directory, run the following example and the independent checks with standard Python 3.

```sh
PYTHONPATH=checks python3 - <<'PY'
from fractions import Fraction
from grid import miss_distribution

law = miss_distribution(4, Fraction(1, 2))
print(sum(q for (_, missed), q in law.items() if missed == 4))
PY
python3 checks/verify.py
```

The example prints 1/8, the probability that all four interior strips have width one. The distribution keys count all cells in the square, including both exterior cells, and the number of missed cells. Every missed cell uses strict polygon interior.

The checker compares 300 short high-weight-delimiter inputs against full affine-gap dynamic programming and 60 fixed-unit-matrix inputs under ordinary or free end gaps. It tests 200 polygons on two grids against direct enumeration, validates line residues and rounded mesh witnesses, and enumerates every subset of candidate thresholds under 21 finite Bernoulli laws. The original protein dataset is the authors' empirical observation.

## Lean and Palomar

The [Palomar directory](lean/palomar/GridSampling) contains 12 uncompiled benchmark statements, the solution wrapper, comparator configuration and metadata. Six targets have written proof bodies. The [proof module](lean/GridSampling/Bounds.lean) marks six obligations covering the full alignment construction, the adjacency counts, the probability generating function, the expectations, concentration and the uniform mesh theorem. The manuscript proves each; formal completion and kernel verification remain pending. The shared definitions, registry source requirements, metadata and benchmark names were checked.
