# Exact laws for parsimony edge reconstructions

Question **maddison1995.1** (1995): extend probability calculations to correctly
reconstructed branch changes, reconstructed branch-change counts, and total
parsimony scores. This package gives a proposed partial resolution with an exact
algorithm, a [paper](docs/paper.pdf), and matching Lean proofs.

## Result

For every fixed alphabet and integer cost bound, the algorithm computes the joint
law of the true states at a selected edge, the whole-tree minimum score, and the
**complete set of compatible endpoint pairs across all globally optimal ancestral
assignments**. It supports arbitrary branch-specific Markov matrices, a nonuniform
root distribution, zero transition probabilities, and asymmetric nonnegative
integer parsimony costs. The mathematical statements allow real probabilities;
the reference implementation uses exact rational arithmetic.

The complete pair set gives possible and forced endpoint correctness, possible
and forced change correctness, and all supported reconstructed branch-cost values.
Supplied marked edge kernels additionally retain actual mutation counts one
coefficient at a time. Endpoint differences and actual CTMC mutation counts are
kept distinct.

The key finite reduction caps each component's normalized conditional cost vector
at **B + 1**, where B bounds a joining-edge cost. A pair of component minimizers
costs at most B across the edge, so a residual exceeding B cannot occur in any
global optimum. The proof preserves **all tied pairs**, including tip endpoints.
A leaf-repair argument proves that the finite penalties used internally implement
the original hard observed-tip constraints exactly.

For fixed alphabet size and B, score-free laws for **all edges take O(n)** arithmetic
operations. A complete score-tracked law for **one edge takes O(n²)**; computing all
of them has the safe bound **O(n³)**. The alphabet dependence is exponential.

## Scope and prior work

Score distributions themselves are already in Margulies et al. (2003),
[doi:10.1101/gr.1602203](https://doi.org/10.1101/gr.1602203). The proposed contribution
is the compatible joint edge law, ambiguity-sensitive correctness calculations,
and bounded-cost extension. Classical Sankoff/Fitch recurrences and finite-sum
aggregation are credited in the paper.

Uniform weighting over all complete globally optimal histories is outside this
package because support sets discard multiplicities. Actual mutation-count
laws require supplied marked kernels. The analysis assumes those kernels
and works coefficient by coefficient.

Maddison's discussion on p. 480 identifies both branch reconstruction and whole-tree score as extensions of his node-state method. See [the source paper](https://doi.org/10.1093/sysbio/44.4.474), [selection notes](SELECTION.md), and [verification record](VERIFICATION.md).

## Reproduce

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync.py --check
python checks/build_package.py
```

The exact checker compares the dynamic program with independent enumeration of
all true histories and all hard-feasible ancestral assignments. It checks 58,264
clipping cases, 72 complete tree-edge laws, and 72 corresponding score-free laws.
`checks/edge_laws.py` exposes `ExactTree.edge_law` and `ExactTree.edge_report`.

Rebuild the paper with two `pdflatex paper.tex` passes in `docs/`.

## Lean and Palomar

Lean and Mathlib are pinned to **v4.37.0-rc1**, including the copied dependency lock.
The theorem `EdgeLaws.edge_law_hard_exact` equates the finite table with the law obtained by enumerating true histories and optimal assignments subject to hard observations. Challenge and Solution use their own copy of the tree definition. Run `python3 lean/scripts/sync.py --check` to verify the declarations against the library.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The self-contained [submission archive](palomar-submission.zip) contains the paper,
pinned Lean project, Challenge/Solution, Comparator configuration, v0.4 metadata,
exact checker, source audit, license, and manifest. `submission.json` names the
entry points. The following commands run the pinned build and axiom audit.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The-Anh Vu-Le directed the research. See the [Apache 2.0 license](LICENSE).
