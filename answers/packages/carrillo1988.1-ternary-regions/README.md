# Higher-dimensional alignment bounds and ternary projection regions

**Literature and Claimed for `carrillo1988.1`.** Kobayashi and Imai gave the all-dimensional estimator and higher-dimensional pruning in 1998. Konagurthu and Stuckey later derived incremental bounds. Every pair occurs in exactly binom(N−2,d−2) projections on d of N rows. This gives a certified cost cap for each projection. [Original question, §8](https://doi.org/10.1137/0148063) · [1998 answer, Theorems 4, 8–9](https://doi.org/10.11234/gi1990.9.120) · [2006 incremental bounds, §§4–5](https://doi.org/10.1089/cmb.2006.13.668).

Our companion result concerns a subsequent search whose input is a collection of arbitrary permitted projection cells. For one-letter rows, testing for a second admissible nonzero successor is NP-complete with tables on at most three rows. Each table can be represented as a union of complete projected paths, and all preserve the unique global optimum. A width-three CNF formula on n variables gives exactly one additional complete alignment per satisfying assignment, all with unit sum-of-pairs cost 2(n+1)². The construction does not establish hardness for the numerical cutoffs used by the published algorithm.

[Paper PDF](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Prior work](docs/CREDITS.md)

## Reproduce

`python3 checks/verify.py` exhaustively compares each table system with its formula on 193 test formulas and validates the multiplicity identity at 28 choices of dimension. `ternary_regions(n, clauses)` in `checks/regions.py` returns a row count and an explicit table per scope. Each clause contains three (zero-based variable index, Boolean polarity) pairs. An empty formula and repeated literals are allowed.

## Lean and Palomar

Run `lake build` and `lake env lean scripts/Audit.lean` in `lean/`. All nine unchanged targets pass the pinned Lean 4.36.0 build, exact-target axiom audit and Comparator using con-ron, NanoDa and Lean default kernels. The exhaustive audit checks 173 library/Solution declarations, including private/generated helpers, with only `propext`, `Classical.choice` and `Quot.sound`. All original Lean files, twelve theorem/lemma signatures and Comparator configuration are preserved. Challenge alone contains nine intentional benchmark holes. [Source and verification report](docs/VERIFICATION.md) · [Standalone reproduction](SUBMISSION.md).

| Paper | Solution statements |
| --- | --- |
| Theorem 1, higher-dimensional budget | `multiplicity`, `tally`, `cap` |
| Theorem 2, first moves | `endpoints`, `encoded_iff`, `intermediate_iff` |
| Theorem 3, complete alignments | `middle_order`, `complete_paths`, `alternative_cost` |

The Lean statements give the two endpoint models, unique encoding for each other model, complete path types and two-column cost. The manuscript deduces the decision and counting consequences using 3-SAT and explains why every unrestricted optimum survives. [Challenge](lean/palomar/HigherProjection/Challenge.lean) · [Solution](lean/palomar/HigherProjection/Solution.lean) · [Registry metadata](lean/palomar/HigherProjection/formalization.yaml).

The historical question remains **Literature/Solved**; the arbitrary-table alignment construction remains our separate **Claimed** extension. Generic nonconstant satisfiability and enumeration hardness are prior work. The new promises are the alignment interpretation, exact path bijection, optimum preservation and common cost. Their classical complexity and alignment bridges are manuscript arguments beyond the stated formal core.
