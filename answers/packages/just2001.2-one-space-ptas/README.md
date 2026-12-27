# Approximating sum-of-pairs alignment over all shifts

**Partial answer to `just2001.2`.** For any fixed rational matrix with zero diagonal and strictly positive off-diagonal entries on letters and the gap, there is a deterministic PTAS for unrestricted shifts (gap-0) and for a single end gap (gap-0-1). The result permits asymmetric costs in input order and a fixed nonnegative opening charge per projected run for equal-length words. Under additive costs the scheme applies to arbitrary explicitly listed representatives, including alignments with a fixed bound on internal gap runs per row.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Algorithm](shift.py) · [Checks](check.py) · [Lean statements](lean/palomar/ShiftSP/Solution.lean)


## Scope

Just and Della Vedova give a PTAS for the metric gap-0-1 alignment problem via metric switchboard location with a fixed bound on the number of representatives per row. [Just, p. 618](https://doi.org/10.1089/106652701753307511) · [Just and Della Vedova](https://doi.org/10.1287/ijoc.1040.0093) · [Just, slides 16 through 20](https://sites.ohio.edu/just/TALKS/MSA.pdf#page=18)

The algorithm estimates future row costs relative to a reference representative. Each row minimizes the exact cost against the chosen prefix plus the estimated future cost and a squared-distance penalty. The penalty controls the effect of choosing placements from the same sample used for estimation. The scheme permits a polynomially growing number of choices per row. Fully unrestricted gapping can have exponentially many choices and remains open here.

## Reproduction

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The Python implementation uses exact rational arithmetic. The following example has gap-0 optimum $43/2$ and strict gap-0-1 optimum $27$. A fee of $1/4$ is paid per projected gap run. A row pair in different positions pays two fees.

```python
from fractions import Fraction
from itertools import product
from shift import shifts

table = dict(zip(product("AB-", repeat=2), [0, 6, 2, 3, 0, 1, 1, 2, 0]))
for one in (False, True):
    print(shifts(("AAA", "BBB", "AAB"), table, Fraction(1, 2),
                 one=one, opening=Fraction(1, 4)))
```

Use `solve` for arbitrary lists of equal-width representatives. For fixed accuracy the exponent can be large. The implementation enumerates the full product if it fits within the theoretical sample search bound. Setting `trial_size` exercises the sampling algorithm directly. Smaller experimental samples need not achieve the requested ratio.

## Verification

Lean proves the reference inequality, sample existence, comparison against sequential choices, the approximation ratio and the dependence on observed representatives alone. It verifies the normalized table encoding including a label fee, the metric on padded words, end placements and additive compaction. The manuscript constructs the lists, gives the running time and interprets projected gap openings. The Python checks include exact small instances and experimental samples.

[Challenge](lean/palomar/ShiftSP/Challenge.lean) contains statement placeholders for the [comparator](lean/palomar/ShiftSP/comparator.json). The axiom audit covers the library and Solution.

| Declaration in `ShiftSPChallenge` | Manuscript |
|---|---|
| `metric` | Section 1, additive metric |
| `padColumn` | Corollary 4, occupied positions |
| `shiftId` | Corollary 4, recovery of starts |
| `placements` | Corollary 4, strict end choices |
| `compaction` | Corollary 4, common gap deletion |
| `normalized` | Theorem 1, normalized score tables |
| `center` | Lemma 2, centered second moment |
| `discrepancy` | Lemma 2, list construction |
| `sample` | Lemma 2, rescaled sample error |
| `anchor` | Section 2, reference selection |
| `vectorBudget` | Lemma 2, future vector bound |
| `exactFuture` | Lemma 3, prediction with exact changes |
| `residual` | Lemma 3, uniform prediction error |
| `step` | Lemma 3, replacement increment |
| `comparison` | Lemma 3, full pass |
| `accuracy` | Theorem 1, numerical constants |
| `approx` | Theorem 1, reference and samples |
| `divergence` | Section 2, squared read distance |
| `price` | Section 2, comparison with cost |
| `changeBound` | Section 2, squared change norm |
| `representation` | Section 2, prediction identity |
| `validTable` | Section 2, additive encoding |
| `indicator` | Section 2, label changes |
| `validFee` | Section 2, optional fee |
| `observed` | Theorem 1, sampled coordinates |
| `menu` | Theorem 1, allowed choices |
