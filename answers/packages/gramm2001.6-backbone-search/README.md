# Exact pruning from independent quartet placements

**Literature and Claimed for `gramm2001.6`.** Chang, Lin and Rossmanith reduced the worst-case search bounds for minimum quartet inconsistency; Wu, You and Lin published an improved conflict-based search with comparative experiments. This package gives a pruning rule for a different deterministic search that adds leaves in a fixed order. [Original question](https://doi.org/10.1007/3-540-48194-x_23) · [Subsequent branching results](https://doi.org/10.1007/s00224-009-9165-y).

For a fixed backbone, one can minimize all costs on quartets containing at most one outside leaf by independently choosing the best edge for each outside leaf. Every simultaneous choice is realizable. If an edge receives s outside leaves, it contributes (2s−1)!! different refinements. This gives the exact restricted minimum, the number of full trees attaining it and a monotone lower bound for every descendant. The method accepts arbitrary nonnegative quartet cost triples.

[Draft paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Sources and credits](docs/CREDITS.md)

## Reproduce

Run `python3 -B checks/verify.py`. With all other settings held fixed, 18 seeded seven-leaf inputs required 19,170 tested prefixes using only fixed costs and 2,316 using the new bound. Both found precisely the trees accepted by exhaustive enumeration of 945 labeled binary trees per input. Counting the tied restricted optima also agreed with exhaustive enumeration on 54 backbones. The paper gives a family with a superpolynomial difference in tested nodes. These experiments measure nodes on small synthetic examples. They leave comparative wall-clock performance and comparisons with the historical FPT programs unmeasured.

In `checks/search.py`, `search(n,data,budget,lookahead)` returns all accepted trees and a count of tested prefixes. Supply every sorted quartet as a key with a three-element cost vector in the order ab|cd, ac|bd, ad|bc. Taxon 0 is the permanent outgroup. `minimum_and_count(t,n,data)` returns the optimum on the backbone's retained observations and the number of all full trees attaining it.

## Lean and Palomar

All ten original targets pass the pinned full build, dependency audits and Comparator under both NanoDa and Lean's default kernel. The enforcing whole-library audit covers 581 library/Solution declarations and allows only `propext`, `Classical.choice`, and `Quot.sound`. All four original end-to-end obligations are proved over the concrete insertion/quartet definitions. The implementation has no admissions or custom axioms. The independent Challenge retains ten intentional placeholders.

The 25 original definitions, tree datatype and cost abbreviation are unchanged. Every original target is preserved; the only statement-text repairs quote the reserved binder `over` and separate the comparison symbols from `internal` to prevent unintended tokenization. The source review distinguishes the complete unpublished **Claimed** insertion-search extension from the verified published answer to the historical search-tree-improvement request.

| Paper | Challenge targets |
| --- | --- |
| Theorem 1, exact objective and pruning | `exact_projection`, `partial_lower`, `safe_pruning`, `monotone_bound` |
| Theorem 2, completion multiplicities | `weight_one`, `edge_count`, `weight_product`, `exact_count` |
| Theorem 3, search-tree separation | `private_patterns`, `separated` |

[Challenge](lean/palomar/BackboneSearch/Challenge.lean) · [Solution](lean/palomar/BackboneSearch/Solution.lean) · [Registry metadata](lean/palomar/BackboneSearch/formalization.yaml)


[Source/model and proof audit](docs/AUDIT.md) · [Verification receipt](checks/kernel-verification.json) · [Portable archive](submission.zip) · [Checksum](submission.sha256).

```sh
python3 -B checks/verify.py
python3 -B checks/independent_verify.py
pip install -r checks/requirements.txt
python3 checks/source_audit.py
python3 checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BackboneSearch/comparator.json
```

The independent checker uses unrooted graphs and additive distances to check 33,075 quartet codes, 36 accepted sets, 54 restricted minima/tie counts and complete witness optima. It also checks all 228 branching vectors in the published 2010 bound using exact rational arithmetic. Lean is pinned to `v4.37.0-rc1`; the manifest fixes Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Analytic growth, bit complexity and the abstract tree-isomorphism correspondence are mathematical deductions documented in the audit; they are not additional Lean target declarations. No external registry submission is claimed.
