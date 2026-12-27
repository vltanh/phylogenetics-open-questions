# A constant-alphabet SETH lower bound for global multiple LCS

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Construction](reduction.py) · [Lean statements](lean/palomar/BinaryPad/Solution.lean)

For every fixed $k\ge3$ and every $\varepsilon>0$, a deterministic $O(n^{k-\varepsilon})$ algorithm deciding whether the global LCS length of $k$ length-$n$ strings over eight letters exceeds a given threshold would refute SETH. Seven letters suffice for lengths bounded by $n$.

[Abboud, Backurs and Vassilevska Williams](https://doi.org/10.1109/FOCS.2015.14) ask whether an alphabet independent of $k$ suffices for this bound. The construction uses binary padding whose periods depend on the row. For instance, periods 5, 3 and 2 give a common length of 62 at cell counts (12, 20, 30) and 63 at (12, 21, 30). This control of the score lets the lists shift to select any tuple. When a match crosses a block boundary, it consumes cells that would otherwise contribute to the padding score.

## Example

Use Python 3.10 or later. In `grouped_cnf` each signed integer is a literal on a variable numbered from 1. The groups receive variables in cyclic order. Each entry of the returned lists is a bit vector of covered clauses. The formula must have at least one clause. The periods grow rapidly with $k$, so use small instances for explicit strings.

```python
from reduction import grouped_cnf, reduce_cover

rows = grouped_cnf(3, 3, [[-1, 2], [3]])
strings, threshold = reduce_cover(rows)
```

A common subsequence of length strictly greater than `threshold` exists exactly when the formula is satisfiable.

## Checks

From the package directory, run the checks with assertions enabled. The [Python tests](check.py) compare the padding and clause scores with a subsequence search, enumerate assignments and construct full witnesses. The [C++ program](oracle.cpp) computes the exact LCS by prefix dynamic programming on the selector examples. Its expected scores are 769 and 768, with strict threshold 768.

```sh
python3 -B check.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic oracle.cpp -o oracle
python3 -B check.py --cases | ./oracle
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Formal scope

Lean proves the existence of periods, the binary capacity bound and its attainment, the selector equivalence, clause coverage, the length bound and preservation of the threshold under equalization. The final theorem uses lists of local choices with a satisfaction predicate. The manuscript interprets these lists as assignments or vertices and derives the construction time and the SETH implication.

The [independent challenge](lean/palomar/BinaryPad/Challenge.lean) contains placeholders for the target statements. The [solution](lean/palomar/BinaryPad/Solution.lean) imports the proof library. The [audit](lean/scripts/Audit.lean) checks the library and solution against the axiom list in the [comparator configuration](lean/palomar/BinaryPad/comparator.json).

| Declaration in `BinaryPadChallenge` | Manuscript |
|---|---|
| `exists_tight` | Section 2, periods in (1) |
| `one_slot` | Lemma 2, the replacement count for one run |
| `tape_upper` | Lemma 2, arbitrary binary subsequences |
| `allocation` | Lemma 2, attainment under (2) |
| `reserve` | Lemma 3, disjoint intervals in (5) |
| `extract` | Lemma 3, the anchor bound (4) |
| `selection` | Lemma 3, both directions at (3) |
| `code_upper` | Lemma 4, induction on the remaining slots |
| `column_test` | Section 4, first covering row |
| `payload_test` | Section 4, threshold for one tuple |
| `list_test` | Section 4, existence of a covering tuple |
| `linear_length` | Section 5, bound (6) |
| `equalize_ok` | Section 5, longest row and fresh filler |
| `global_test` | Sections 4 and 5, reduction on vectors |
| `equal_test` | Section 5, equal lengths for grouped choices |
