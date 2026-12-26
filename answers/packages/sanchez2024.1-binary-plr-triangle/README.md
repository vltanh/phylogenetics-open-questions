# The triangle inequality fails for binary path-label reconciliation

This directory gives a proposed full negative answer to catalogue question
[`sanchez2024.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv).
The [2025 paper of López Sánchez et al.](https://doi.org/10.1186/s13015-025-00284-8)
asks whether the path-label reconciliation (PLR) dissimilarity satisfies the
triangle inequality when all gene trees are binary.

**It fails for every allowed weight, using the same binary trees for all weights.**
The draft and formalization await human review; this is a claimed result, not a
published resolution.

## Result

Write `P` and `L` for the symmetrized path and event-label costs, so that
`dα = α P + (1 − α) L`, with `0 ≤ α ≤ 1`. Every tree below uses its
lowest-common-ancestor species map, has distinct gene identities, and represents
every species.

| Fixed triple | Genes | Species | `dα(1,2)` | `dα(2,3)` | `dα(1,3)` | Triangle deficit |
| --- | ---: | ---: | --- | --- | --- | --- |
| Compact | 5 | 3 | `α` | `2 − α` | `3` | `1` |
| All pairwise distances positive | 9 | 5 | `2 − α` | `1` | `4 − α` | `1` |

The nine-gene example has component pairs `(1,2)`, `(1,1)`, and `(3,4)`.
Consequently it also defeats every independent nonnegative weighting
`d(u,v) = u P + v L` with `u + v > 0`: its deficit is `u + v`.
Neither an endpoint weight nor a weight chosen using the numbers of genes or
species repairs the triangle inequality. Smaller examples have zero distance
between two trees but different distances to a third. There is no map into a
space satisfying the triangle inequality that preserves all the original
distances, including a distance-preserving quotient.

The [six-page paper](docs/paper.pdf) gives the explicit trees, all directed cost
tables, and the proofs. The [LaTeX source](docs/paper.tex) is self-contained.

### Scope

These are binary reconciliations under the original paper's definition. That
definition permits duplication labels at vertices where a speciation would also
be valid; minimum-duplication labels are not required. The examples contain
redundant duplication edges. The result does not settle the additional
restriction that every input is already least duplication-resolved, or a modified
distance that first contracts such edges. No claim of minimum witness size is
made. The result concerns reconciliation dissimilarity, without assumptions on a
stochastic process generating the trees.

## Verified model

The Lean model uses a binary-tree datatype, natural-number gene identities, and
Boolean paths for species-tree vertices. The finite admissibility certificate
checks all of the following, independently of the displayed numerical costs:

- The species tree is full and binary; its leaves are distinct and prefix-free.
- Every gene leaf has the prescribed extant species, every species occurs, and
  each gene identity occurs once.
- Species maps preserve ancestry, and each speciation separates its children
  into the two species branches.
- Every computed species map is the LCA of its descendant species.
- All six directed node matches are actual target nodes, contain the queried
  gene clade, and are contained in every target clade that contains it.

Finite certificates use `decide +kernel`, with no `native_decide` or compiler-trust
axiom. The weights are first handled in an ordered additive commutative monoid.
`weighted_real` then proves that repeated addition is exactly the original
real-valued linear combination of the two integer costs.

| Paper statement | Lean declarations |
| --- | --- |
| Theorem 1: fixed positive nine-gene witness, all weights | `fixed_binary_plr_failure`, `uniform_plr_costs`, `uniform_weighted_costs`, `uniform_weighted_margin` |
| Theorem 2: compact five-gene witness, all weights | `compact_binary_plr_failure`, `compact_plr_costs`, `compact_plr_positive` |
| Lemma 3: zero-distance label obstruction | `label_admissible`, `label_costs`, `label_violation` |
| Lemma 4: zero-distance path obstruction | `path_admissible`, `path_costs`, `path_violation` |
| Table 1: all directed costs of the small examples | `label_directed_costs`, `path_directed_costs` |
| Corollary 5: no distance-preserving quotient | `no_distance_preserving_quotient`, `fixed_binary_plr_failure` |

The additional directed tables and all model validity checks are in
[`Witnesses.lean`](lean/BinaryPLR/Witnesses.lean). An independent
[Python verifier](checks/verify.py), requiring only the standard library,
recomputes all witnesses and independently checks their LCAs and reconciliation
constraints.

## Verification and Palomar

Lean and Mathlib are pinned to `v4.37.0-rc1`; the dependency manifest pins their
exact revisions. From a clean checkout:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/BinaryPLR/comparator.json
cd ..
python3 checks/verify.py
cd docs
latexmk -pdf paper.tex
```

The solution library and all Palomar solution statements contain no `sorry` and
use only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
The eight intentional `sorry` placeholders belong only to the independent
Challenge module. The Challenge imports canonical definition-only modules and no proof module.
The synchronization script audits that boundary and checks all eight theorem
statements against the Solution. Comparator is configured to check the
statements, allowed axioms, Lean kernel, and NanoDa kernel.

The submission files are in [`lean/palomar/BinaryPLR`](lean/palomar/BinaryPLR):
Challenge, Solution, Comparator configuration, and `formalization.yaml`. The
project path for submission is `sanchez2024.1-binary-plr-triangle/lean`.
See [verification status](VERIFICATION.md) for the checks actually run in this
environment.

All proof modules and the Palomar Solution passed the pinned Lean compiler and
standard-axiom audit. The complete sandboxed Comparator check also **passed**:
all eight statements match, only the permitted axioms occur, and both the Lean
and NanoDa kernels accepted the proofs. See the [machine-readable report](docs/comparator-ci-report.json)
and [GitHub Actions job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46278119417/job/141395902434).
The package is ready for submission; it has not been submitted to Palomar.

## Layout

| Path | Contents |
| --- | --- |
| `lean/BinaryPLR/Defs.lean` | Finite tree model and independent reconciliation/LCA predicates |
| `lean/BinaryPLR/WitnessDefs.lean`, `Witnesses.lean` | Explicit binary trees and separate kernel-checked finite certificates |
| `lean/BinaryPLR/Weights.lean` | General weighted PLR definition |
| `lean/BinaryPLR/Main.lean` | General cost formulas, violations, and quotient obstruction |
| `lean/BinaryPLR/RealDefs.lean`, `Real.lean` | Original real-valued PLR definition and separate all-weight statements |
| `lean/palomar/BinaryPLR/` | Submission package |
| `lean/scripts/` | Axiom audit and definition synchronization |
| `docs/` | Paper PDF and LaTeX source |
| `checks/verify.py` | Independent finite verifier |

## Provenance and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the examples, Lean proofs,
independent verifier, and draft manuscript. The package records AI assistance in
its metadata. No human has reviewed the statements or proofs line by line.
Lean's kernel verifies the formal claims; correspondence with the intended
mathematical definitions remains a matter for review.

Apache-2.0, under the repository's [license](../../../LICENSE).
