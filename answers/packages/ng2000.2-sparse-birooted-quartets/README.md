# A rare reference taxon does not make quartet compatibility tractable

**Question:** [`ng2000.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), posed by Ng, Steel, and Wormald (2000), Section 2, p. 229.

**Status: partial answer.** For every fixed integer `d ≥ 1`, bi-rooted quartet compatibility remains NP-complete under the promise `occurrences(y)^d ≤ number_of_taxa`. Thus a bound `occurrences(y) ≤ n^ε`, for any fixed `ε > 0`, does not give a polynomial algorithm unless P = NP. This is an elementary padding consequence of their published NP-completeness theorem, not a new foundational hardness reduction. The precise threshold between logarithmic and polynomial-root bounds remains unresolved here.

[Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Original paper](https://doi.org/10.1016/S0166-218X(99)00160-2)

## Result

Choose an ordinary taxon `a` distinct from references `x,y`. Add `p` fresh pairs `b_i,c_i` and the quartets `xa | b_i c_i`. The construction:

- preserves compatibility in both directions;
- adds exactly `2p` taxa and `p` quartet records;
- preserves the number of occurrences of `y` exactly;
- preserves valid quartets, distinct records, and the property that each quartet contains exactly one reference;
- keeps every taxon active when the input was active;
- joins every fresh ordinary taxon to `a` in the ordinary-label incidence graph, preserving connectedness when it was present.

Take `p = occurrences(y)^d`. The output has `n + 2r^d` taxa and `m + r^d` records, with `r = occurrences(y) ≤ m`, so its size is polynomial for every fixed `d`. Every output satisfies `r^d ≤ n + 2r^d`.

The same 2000 paper already gives a `5^k poly(n+m)` algorithm when at most `k` quartets omit a common reference. In a bi-rooted instance, `k ≤ occurrences(y)`, so logarithmically many occurrences are tractable. This package does not claim that algorithm as new or settle all low-frequency restrictions.

## What Lean verifies

The witness is an actual inductive binary tree with unique leaves. A quartet is displayed by a separating edge-side clade. Fresh-leaf deletion suppresses unary vertices; its membership, clade, and uniqueness properties are proved by structural induction. The compatibility equivalence is proved for arbitrary witnesses, not assumed as an interface hypothesis.

| Paper | Main Lean declarations |
|---|---|
| Restriction lemma | `mem_erase`, `clade_erase`, `unique_erase`, `displays_erase` |
| Exact reduction | `padding_iff` |
| Sizes and occurrences | `padTaxa_length`, `padInput_length`, `rare_occurrences`, `common_occurrences` |
| Validity, distinctness, activity | `all_valid`, `nodup_padTaxa`, `nodup_padInput`, `active_padding`, `preserves_exactly_one_root` |
| Incidence preservation | `fresh_adjacent`, `old_adjacency`, `connected_padding` |
| Every fixed exponent | `polynomial_padding`, `polynomial_size` |

All new numbered mathematical results in the paper match these Lean statements. The paper's NP-completeness consequence invokes the published source theorem and standard polynomial-time/certificate arguments. Complexity classes, Cook–Levin, and the original Betweenness reduction are not formalized here.

## Reproduce

Lean is pinned to `v4.37.0-rc1`; no Mathlib or other external Lean dependency is required.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/SparseBirooted/comparator.json
cd ..
python3 checks/verify.py
cd docs
latexmk -pdf paper.tex
```

`Audit.lean` traverses every declaration of the proof library and Solution, rejecting dependencies on anything beyond Lean's standard axioms. The independent Challenge copies the definitions and has intentional theorem holes; the Solution and proof library contain no holes. The comparator is configured to validate the Challenge/Solution theorem match with the Lean kernel and NanoDa. In this workspace, its sandboxed run from a clean project copy was blocked during challenge-build initialization by `bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted`. No comparison or external-kernel success is claimed. Normal Lake compilation, the audit of all 294 library/Solution declarations, copied-definition checking, and the independent graph checks passed. The comparator must be rerun on a host supporting the required network namespace before reporting Palomar validation.

The Python check separately enumerates ordinary adjacency-list trees and uses vertex-disjoint paths to test quartet display. It compares every attainable old-quartet truth profile before and after padding, which covers every possible source quartet subset on the tested taxa. It checks `(n,p) = (4,0), (4,1), (4,2), (5,1)`, including all 10,395 eight-leaf trees.

## Layout

- `lean/SparseBirooted/`: definitions and proofs.
- `lean/palomar/SparseBirooted/`: independent Challenge, Solution, comparator configuration, and `formalization.yaml`.
- `lean/scripts/`: definition synchronization and axiom audit.
- `docs/`: draft paper and source.
- `checks/verify.py`: independent graph/path verification.

For Palomar, use `ng2000.2-sparse-birooted-quartets/lean` as the project path. No submission has been made.

## Credits and limitations

The-Anh Vu-Le directed the work. OpenAI ChatGPT developed the padding formalization and wrote the code, checks, and manuscript. Publication priority and independent human review are pending. The result is a verified partial answer to the source question; it does not warrant marking every low-frequency variant solved.

Apache-2.0, under the repository [license](../../../LICENSE).
