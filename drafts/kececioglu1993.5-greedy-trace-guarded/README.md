# A least-loss obstruction for general trace-alignment graphs

**Question:** `kececioglu1993.5` (1993). **Scope:** general alignment graphs.
The pinned Lean build, declaration audit, and Comparator replay in Lean and Nanoda passed.

For three sequences of lengths `n+1, n+1, 2`, we construct an alignment graph
using only edge weights **1, 2, and 4**. Every complete run of the precisely
defined minimum-immediate-loss rule retains weight **8**, while the optimum is
**max(2n+4, 8)**. All score-relevant greedy choices are unique. The current
characters form a single exposed component throughout the run, so restricting
the choice to a source component does not remove this counterexample.

**This does not settle the original promised problem.** Kececioglu develops the
algorithm for pairwise alignment graphs, where the matches between each two
sequences already form a pairwise trace. Our guards violate that promise. The
result applies to general alignment graphs and to an implementation that follows
the paper's stated least-immediate-loss criterion. The exact free-character
minimum-cut convention and the approximation question on the original promised
class remain unresolved here. No claim is made against every “simple variant.”

## Deliverables

- [Paper source](docs/paper.tex) and [paper PDF](docs/paper.pdf).
- [Literal definitions](lean/GreedyTrace/Defs.lean) and [Lean proof](lean/GreedyTrace/Main.lean).
- Independent [Challenge](lean/palomar/GreedyTrace/Challenge.lean),
  [Solution](lean/palomar/GreedyTrace/Solution.lean),
  [Comparator configuration](lean/palomar/GreedyTrace/comparator.json), and
  [formalization metadata](lean/palomar/GreedyTrace/formalization.yaml).
- [Source-fidelity and scope record](SOURCE_AUDIT.md).
- [Verification status](VERIFICATION.md) and [paper-to-Lean map](PAPER_TO_LEAN.md).
- [Independent alignment/SCC computation](checks/source_scc_audit.py).
- [Submission descriptor](SUBMISSION.json) and reproducible [package builder](checks/package.py).

The portable [submission.zip](submission.zip) contains the manuscript and Lean project. Rebuild it with `python3 checks/package.py`.

## Exact construction

The rows are `x₀…xₙ`, `y₀…yₙ`, and `z₀z₁`. The graph has:

| Edges | Weight |
|---|---:|
| `xᵢ–yᵢ₊₁`, for `i<n` | 2 |
| `xᵢ–y₀`, for `i<n` | 1 |
| `xₙ–z₀` and `y₀–z₁` | 4 |
| `y₀–z₀` | 1 |

Greedy emits `x₀,…,xₙ₋₁` separately: each costs 3, while any column involving
`y₀` or `z₀` loses at least a weight-4 anchor. It then retains the two anchors.
The optimum proof quantifies every ordinary alignment through increasing
column maps. Retaining both anchors prevents all other matches. An alignment
retaining every weight-2 edge and one anchor attains `2n+4`.

The Lean development defines actual edge cut and gain functions, then proves
the unique greedy choices and both existence and score of complete runs. It
does not assume that the algorithm takes a designated bad schedule. For every
proposed integer factor `K`, the explicit instance `n=4K` has a feasible score
`8K+4 > K·8`; a separate theorem covers every real factor.

## What was rejected

Deleting guards and halving the other weights gives a pairwise alignment graph
with global least-loss score 4 and optimum `max(n+2,4)`. It initially looked like
a counterexample to the original heuristic. The source-component restriction,
using the paper's **immediate** precedence relation, changes the execution;
the exact audit finds optimal outputs on that family. We retain this as a
documented failed route, not a resolution of the promised case.

## Reproduce

Run the exact graph checks and the source correspondence check:

```sh
python3 checks/source_scc_audit.py
python3 lean/scripts/check_source.py
```

The source audit covers 24 graph instances (`n=1,…,12`, guarded and unguarded),
computes the exact alignment-DAG optimum, and follows **all** tie outcomes for
both global and source-component-restricted greedy rules.

Run the Lean and Comparator checks with the pinned dependencies:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GreedyTrace/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1` and transitive revisions are locked.
The declaration audit found only standard Lean axioms. The twelve Challenge
placeholders are intentional. The manuscript and PDF record the initial source
audit. [Verification record](VERIFICATION.md).

## Credits and license

The-Anh Vu-Le directed the research task. OpenAI Codex developed and reviewed
the mathematical argument, draft code, and manuscript. A second agent caught
the source-component obstruction to the first proposed family and independently
checked the corrected one. Human review and exhaustive historical-priority
checking remain outstanding. Apache-2.0; see [LICENSE](LICENSE).
