# Minimum shared sibling unions and longest cluster sequences

**Verification, 29 November 2026.** The pinned Lean build and axiom audit passed. Sandboxed Comparator accepted all 24 targets. The draft notes below record the original review.

**Question:** `li2014.3`, Li's 2014 thesis, Chapter 8, p. 96.  
**Result:** a proposed polynomial solution for the stated model of two rooted multifurcating trees with soft polytomies.

- Find a minimum-cardinality shared sibling union in **O(n³)** arithmetic operations, without a degree bound.
- The same search minimizes **nonnegative integer leaf weights**, including zeros.
- Every complete sequence of **inclusion-minimal** shared-cluster contractions has the same length and is longest even among unrestricted legal sequences.
- Repeating the minimum-cardinality search therefore gives a **longest sequence in O(n⁴)** arithmetic operations.
- The structural sequence theorem holds for an arbitrary finite hard-clade family, hence any number of input trees. The stated runtime bounds are for **two** trees.

Read the [draft paper](docs/paper.pdf), its [LaTeX source](docs/paper.tex), the [theorem correspondence](docs/theorem-correspondence.md), and the [source/attempt record](docs/sources-and-attempts.md).

## Concurrent work and contribution

[Concurrent PR #51](https://github.com/vltanh/phylogenetics-open-questions/pull/51), prepared during this batch, independently addresses the same question through pair-seed closure and a hierarchy-exchange proof. Its general-family method has stated bounds **O(m n³)** for minimum search and **O(m n⁴)** for a complete sequence, with `m` input hard clades; for two trees these become **O(n⁴)** and **O(n⁵)**. This package provides a complementary **O(n³)/O(n⁴) two-tree search/sequence algorithm**, explicit nonnegative-weight support, and an independently derived component/diamond proof. The overlapping polynomial-solvability and longest-sequence conclusions are acknowledged concurrent work; no separate first-resolution claim is made.

The elementary compatibility closure facts are established adjoint/saturated-patchwork background: Dress, Moulton, Steel and Wu, [*On Patchworks and Hierarchies*](https://arxiv.org/abs/1202.2460), Proposition 4.2 and Lemma 4.3. They are independently reproved in the Lean source.

## What the result proves

For a fixed parent in each tree, join leaves that belong to the same child fiber under either parent. A component is safe when every leaf lies below both parents. **All shared sibling unions are exactly unions of safe components.** The inclusion-minimal nontrivial local unions are one component of size at least two, or two singleton components. Comparing the large components with the two cheapest singleton components avoids child-subset enumeration.

The sequence result uses actual current blocks of original taxa. Their lifted unions must be compatible with every original hard clade. A proved quotient-hierarchy construction shows that this condition is exactly a shared sibling union in the current, collapsed trees. Distinct intersecting minimal choices must be pairs; disjoint choices commute, and overlapping pairs reach the same merged triple in two steps. Every larger legal merge has a positive-length refinement by minimal moves to the **identical** partition. Termination and these concrete diamonds prove unrestricted longest-sequence optimality.

“Minimum” cardinality and “inclusion-minimal” are distinct. The formal proof does not assume they coincide. Arbitrary zero-weight optima need not be minimal; a cardinality tie rule restores minimality. The provided sequence command uses unit weights on **current leaves**, so a collapsed block counts as one leaf.

## Executable solver

No optional Python packages are required. A tree is a nested list with at least two children per internal node; leaves are distinct strings. Both trees must have the same leaf labels. The source's labelled unary stem root is omitted.

```sh
python checks/solver.py checks/example.json
python checks/solver.py checks/weighted_example.json
python checks/solver.py checks/example.json --sequence
```

The minimum-search output includes the selected leaves, both parent paths and child-index sets, and the safe components of the witnessing pair. Sequence output includes every extracted tree pair and the remaining collapsed label. `--sequence` rejects a weights object so its current-leaf objective is explicit. The final residual pair is counted as the final contraction; excluding it subtracts one from every nonempty complete sequence and does not change optimality.

## Lean and Palomar status

**Source-reviewed, uncompiled Lean draft.** No Lean compilation, kernel verification, executed axiom audit, Comparator replay, NanoDa replay, or external Palomar submission is claimed.

- `lean/SharedClusters/` contains the full proof library, with no `sorry`, `admit`, or new axiom declarations.
- `lean/palomar/SharedClusters/Challenge.lean` contains **24 intentional target holes**, importing only theorem-free `Defs` and `RunDefs`.
- `Solution.lean` proves the identical independent statements by importing the library.
- `comparator.json` lists those 24 targets and the standard permitted axioms.
- `formalization.yaml` uses schema **v0.4**, with exact scope and source-reviewed status.
- `lakefile.toml`, `lean-toolchain`, and `lake-manifest.json` pin Lean and Mathlib to the reference layout's `v4.37.0-rc1` toolchain and dependency commits.

The challenge and solution share the nominal tree type. The challenge neither copies a different tree type nor imports a proof module. It asserts both existence of the actual quotient tree and the exact semantic bridge for trees having the independently defined quotient clades. The core global theorem derives its diamond and positive refinements from literal compatibility; no oracle or diamond assumption is supplied to the headline theorem.

Prepared replay commands, **not run here**:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The finite correctness and optimality statements match the paper. Running-time and bit-cost analysis are paper-level arguments; no machine cost model for Python is formalized. The source's hybridization-number additivity theorem is background, not a new formalized claim here.

## Reproduction checks

```sh
python checks/check_minimum.py
python checks/independent_sequences.py
python lean/scripts/check_package.py
```

Saved results report:

| Check | Scope | Outcome |
|---|---:|---|
| Exhaustive partial child maps | 66,430 map pairs; 199,290 weighted minima | Passed |
| Executable nested-tree solver and contractions | 2,362 tree pairs; weighted search and full sequences | Passed |
| Independent literal-tree/partition-state audit | 29,328 tree pairs; 640 families; 3,895 states; 4,588 minimal choices; 2,047 diamonds | Passed |

These checks support model fidelity and catch implementation mistakes; they do not replace proof replay. Full publication priority and independent human review remain outstanding. The result solves the specified cluster preprocessing question and does not claim a polynomial algorithm for hybridization number.
