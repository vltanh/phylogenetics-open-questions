# SBiX can cycle under strict local improvement

**Verification:** The full Lean build, axiom audit, sandboxed Palomar comparator (including Lean and NanoDa), specification synchronization, and independent exact checker passed in [CI](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270422059/job/141369881431). Comparator judgement: `accepted`. The manuscript remains a research draft without independent human review.

**Question:** `tria2010.3` (Tria et al., 2010). Can a global function have the same signs of change as the positive-exponent SBiX local costs?

**Result:** No in general. At the paper's principal exponent `k = 5`, an explicit strict metric on six taxa admits four strictly improving nearest-neighbor interchanges that return to the starting tree. Thus no real-valued potential, or potential into any preordered set, can strictly decrease on all improving moves. Every positive rational scaling gives another strict-metric counterexample. Six explicit binary sequences of length 26 realize twice the matrix as their Hamming counts. Adding invariant sites gives examples at every length at least 26, including 500 and 1000 sites, for normalized Hamming distances.

This settles the general existence question negatively. It does not claim failure at every positive exponent, minimum witness size, or nontermination probabilities for a specified randomized scheduler.

## What is proved

The distance matrix is

```
0 5 8 8 9 6
5 0 9 9 6 5
8 9 0 8 5 5
8 9 8 0 9 7
9 6 5 9 0 5
6 5 5 7 5 0
```

All off-diagonal entries are between 5 and 9, so all triangle inequalities on distinct taxa are strict. Join two rooted subtree roots by an edge, denoting the result `[L | R]`. Set

- `L0 = (0,(1,2))`, `L1 = (1,(0,2))`;
- `R0 = (3,(4,5))`, `R1 = (4,(3,5))`.

The cycle is `[L0|R0] → [L1|R0] → [L1|R1] → [L0|R1] → [L0|R0]`. Every arrow is an actual NNI. Lean defines subtree weights recursively, evaluates the exact SBiX quartet frustration and weighted costs, and proves every comparison. The cycle is not assumed as a hypothesis.

| Result | Lean |
|---|---|
| Strict metric and each label used once | `witness_metric`, `labelled` |
| Four improving NNI moves | `improves01`, `improves12`, `improves23`, `improves30` |
| No potential into any preorder | `no_potential` |
| A strict metric without a potential | `strict_metric_without_potential` |
| Scaling formulas for any nonnegative integer exponent | `frustration_scaled`, `cost_scaled`, `improves_scaled` |
| Infinite family at positive rational scales | `no_potential_scaled` |
| Exact 26-site binary alignment | `sequence_lengths`, `hamming_matrix`, `hamming_counterexample` |
| Binary alignments of every length at least 26 | `hamming_append_same`, `padded_matrix`, `padded_hamming_counterexample` |

The sequence theorem concerns observed normalized Hamming distances; it does not apply a nonlinear distance correction or assert a substitution-model expectation.

The definitions use a distinguished edge to encode the same ordinary unrooted trees. A potential on unrooted trees would pull back to these representations, so the contradiction applies to it as well. Only the two move orientations needed for the cycle are encoded; failure on this subset already excludes a potential for all NNI moves.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/SBiX/comparator.json
cd ..
python checks/verify.py
cd docs
latexmk -pdf -interaction=nonstopmode paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The challenge contains intentional unproved statement placeholders; the solution and mathematical library contain none. `checks/verify.py` uses only Python's standard library and exact fractions, constructs the actual binary-tree graphs, checks that one internal split changes per step, and recomputes every cost change.

## Files and review

- `lean/SBiX/`: definitions and proofs.
- `docs/paper.tex`, `docs/paper.pdf`: the draft paper.
- `checks/verify.py`: independent exact certificate checker.
- `lean/palomar/SBiX/`: challenge, solution, comparator configuration, and submission metadata.

The-Anh Vu-Le directed the work. OpenAI Codex produced the certificate, proofs, formalization, and draft. No human mathematical review is recorded. The specific primary source and the exact scope of its question are documented in the paper. Submission has not been made.

License: Apache-2.0, as in the repository root.
