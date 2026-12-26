# Exact cost distributions of duplication–loss reconciliations

**Question:** `doyon2009.1` (Doyon, Chauve and Hamel, 2009).

The original conclusion distinguishes already available enumeration under all
three event costs from the open counting question for loss and mutation
budgets. This project supplies a coefficient dynamic program for that exact
finite species-cell mapping model. It counts every cost class without listing
all reconciliations, including arbitrary nonnegative integer duplication and
loss weights.
It also recovers the complete joint `(duplications, losses)` profile, including
dominated event pairs, from one histogram using a proved injective encoding.

## Verification

All eight mathematical modules and the separate Palomar Challenge and Solution
compile with Lean `v4.37.0-rc1`. The eleven-declaration axiom audit reports only
Lean's standard `propext`, `Classical.choice` and `Quot.sound`; it reports no
`sorryAx` or custom axiom. The proof modules and Solution contain no `sorry`.
The Challenge has five intentional theorem placeholders.

The Challenge imports the canonical definition-only modules, without importing
any proof module. The synchronization script audits this boundary and its exact
theorem statements. The complete clean sandboxed Comparator check **passed**
for all five targets, including statement equality, the permitted standard axioms,
and both Lean and NanoDa kernels. The [full report](docs/comparator-ci-report.json)
comes from [GitHub Actions run 46278119417](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46278119417/job/141395902419),
commit `9adb75714a3b9711d2d048edda75112f1209d771`. Earlier unsuccessful local
attempts are retained as historical records. The package is ready for submission;
it has not been submitted to Palomar.

The executable Python implementation has passed 29 independent exhaustive
mapping comparisons and 224 budget-truncation checks.
One additional comparison checks the entire joint profile of a nontrivial
16-reconciliation instance against direct event-pair enumeration; another
checks a budget query with a duplication weight of `10**30`. These
checks are not a replacement for the full proof.

## Model and result

A species cell is a vertex or its incoming edge. Gene leaves are fixed to
extant species; internal genes may map to their LCA vertex or an ancestral
edge. Global validity checks every strict ancestor pair. Losses count actual
species vertices strictly between the images of a gene-parent/child pair.

The DP works over any commutative semiring, with vertex weights indexed by
rooted-subtree value and cell. Identical rooted subtrees share weights while
their vertex positions remain distinct mapping choices. With polynomial
weights it yields

`coefficient k = number of valid reconciliations of cost k`.

A separate theorem proves that summing coefficients through `K` is exactly
the cardinality of the set of valid maps with actual cost at most `K`.

Every reconciliation has cost at most

`internalGeneVertices × (duplicationWeight + 2 × lossWeight × speciesVertices)`.

For `I` internal gene vertices and `n` species vertices, set `B = 2*I*n + 1`.
Every valid loss count is smaller than `B`. Therefore coefficient `B*d + l`
of the histogram with weights `(B,1)` is exactly the number of maps with
`d` duplications and `l` losses, for `l < B`; larger loss counts are impossible.
The Lean theorem proves this full joint profile without a Pareto restriction.

Thus all coefficients can be computed using polynomially many arithmetic
operations for the unit duplication, loss and mutation costs. The bounded
joint profile also supports budget queries with arbitrary binary-encoded
event weights in polynomial bit complexity. Only dense scalar output that
stores every intermediate zero coefficient has a pseudopolynomial size
bound for such weights. The runtime and
bit-complexity analysis is explicitly outside the Lean theorem statements.
The baseline
root is pinned to its LCA vertex, with no edge above the species root. A forced
root duplication may therefore give zero reconciliations, as required by the
baseline convention. The Python API's optional stem extension is not included
in the formal species-tree type.

## Files

- `lean/GDLCount/Defs.lean`: actual cells, LCA predicate, global/local maps, DP.
- `lean/GDLCount/Model.lean`: concrete transitivity and local/global equivalence.
- `lean/GDLCount/Counting.lean`: generic weighted sum–product correctness.
- `lean/GDLCount/CostDefs.lean`: additive costs and concrete histogram.
- `lean/GDLCount/Cost.lean`: monomial weights and cost bound.
- `lean/GDLCount/Main.lean`: exact coefficients, cumulative budget counts and zero tail.
- `lean/GDLCount/JointDefs.lean`: event counts and the explicit integer radix.
- `lean/GDLCount/Joint.lean`: cost linearity and complete joint-event counting.
- `docs/paper.tex` and `docs/paper.pdf`: matching mathematical draft.
- `docs/verification.txt`: actual Palomar module and axiom-audit output.
- `docs/LITERATURE.md`: original question, related algorithms, scope of novelty.
- `checks/count_reconciliations.py`: exact integer implementation and independent checks.
- `lean/palomar/GDLCount/`: independent Challenge, Solution, comparator configuration and metadata.

The general use of generating functions and sum–product DP is established.
The contribution is the explicit verified counting answer in
this model. Biological likelihood, gene/species tree inference, uniform
sampling of histories, and the optional Python stem extension are not claimed
as formally verified results.

The Python API `count_joint(species, gene)` returns a dictionary whose keys
are `(duplication_count, loss_count)` pairs. Summing selected entries supports
joint event budgets or any other event-pair filter.
`count_weighted_budget(species, gene, duplication, loss, budget)` uses that
bounded profile directly, including when the weights and budget are very large.

## Reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/GDLCount/comparator.json
cd ..
python3 checks/count_reconciliations.py --self-test
```

Lean and Mathlib are pinned at `v4.37.0-rc1`. Challenge theorem bodies are
intentionally `sorry`; the Solution and mathematical proof modules must have
none. No claim of novelty follows solely from kernel verification.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex developed the argument,
implementation, Lean source and draft. No independent human review is claimed.
License: Apache-2.0, as in the containing repository.
