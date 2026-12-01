# Global symmetry diagnostics for general Markov trees

**Status: Partial** for `jayaswal2005.4` (Jayaswal, Jermiin and Robinson, 2005).

The statistical calibration question remains open. This package supplies an exact diagnostic on a fitted hidden-label orbit, a complete distinct-marginal feasibility criterion, and a positive four-state family showing that coordinate descent can have an arbitrarily bad strict local minimum even when the global optimum is positive.

## Main result

On a four-leaf tree, explicit strictly positive joint matrices with uniform endpoint marginals give, for every rational `0 < t < 1`:

- Unique global score `24 t² / 160000`.
- A strict one-node coordinate local minimum `(64 + 16 t²) / 160000`.
- Every other gauge is separated from the global optimum by at least `40 / 160000`.
- Every one-node change from the local minimum increases the score by at least `384 / 160000`.
- Approximation ratio `(8 + 2 t²) / (3 t²)`, unbounded as `t` decreases.

The score is the **full squared Frobenius antisymmetry**, summed over edges. These are actual compatible four-state joint distributions, not arbitrary cost tables. The result does not claim the specific NSGTR approximation of Zou et al. (2012) has this example.

## Exact algorithm and scope

A rational reference solver globally minimizes finite additive edge scores over all hidden-state permutations while fixing observed labels. Classical min-sum tree dynamic programming yields all **vertex-root** values after `2 sum_edges |D_u||D_v|` state-pair evaluations. For alphabet size `k`, this is `O(|E|(k!)²)` after edge tables are available; direct symmetry-table construction costs `O(|E| k² (k!)²)`. The factorial alphabet dependence is explicit. Only a selected root's witness is expanded.

For symmetry costs the value is root-independent. The Python API also accepts arbitrary directed cost tables, including precomputed NSGTR-fit tables; this does not optimize continuous model parameters or root positions inside edges.

When every node marginal has distinct entries, matching each marginal to an observed anchor gives at most one candidate gauge. That candidate is sufficient exactly when it fixes observed labels and passes every edge-symmetry test. The marginal restriction is a zero-feasibility shortcut and must not restrict approximate-score optimization.

## Literature and novelty

Hidden-state nonidentifiability is **already established** by Chang (1996) and Zou et al. (2011). Classical tree dynamic programming is credited to Sankoff (1975); we claim an application, not a new generic optimization principle. Kaehler (2017) provides true-label recovery under additional structural assumptions, a different task. The proposed new contribution is the explicit positive local-search obstruction and its exact use in an orbit-symmetry diagnostic. See [research/LITERATURE.md](research/LITERATURE.md).

## Files

- [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex): five-page draft.
- [lean/](lean/): pinned Lean/Mathlib project, canonical definitions, proof drafts, independent Challenge/Solution, Comparator and metadata.
- [src/global_symmetry.py](src/global_symmetry.py): exact rational solver.
- [checks/](checks/): independent computations and the 576-row coefficient certificate.
- [FORMALIZATION.md](FORMALIZATION.md): precise paper-to-Lean map and unformalized implementation boundary.
- [research/VERIFICATION.md](research/VERIFICATION.md): exact checks and source-review record.
- [SUBMISSION.md](SUBMISSION.md), [submission.zip](submission.zip): Palomar preparation.

```bash
python checks/verify.py
python src/global_symmetry.py checks/example.json
python checks/package.py --check
```

## Verification

Exact checks cover all 576 permutation pairs, 575 global and 46 one-coordinate comparisons, 2,880 matrix-polynomial comparisons, 150 all-root brute-force instances (10,784 assignments), 1,106 directed candidate evaluations and all 256 full quartet leaf probabilities.

**Lean is source-reviewed and uncompiled.** The draft has no source proof placeholders outside the independent Challenge. Elaboration, kernel checking, executable axiom inspection, Comparator/NanoDa, human review and external Palomar submission remain unrun. The supplied code is not a calibrated statistical significance test.
