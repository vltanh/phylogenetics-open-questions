# Uniform subdivision and robust st-orientations

This directory addresses catalogue question **`docker2026.3`**, Question 3 of
[Döcker and Linz (2026)](https://arxiv.org/abs/2608.28654). For each fixed
`q ≥ 2`, they ask whether it is NP-hard to decide if a graph with designated
vertices `s,t` has an acyclic orientation with unique source `s` and unique
sink `t` that stays acyclic after reversing **exactly `q` distinct arcs**.

The reduction replaces every edge by a path of length `q`. The subdivision
has such an orientation if and only if the original graph has an
st-orientation safe under any one-arc reversal. The latter is the
non-transitive st-orientation problem proved NP-complete on cubic graphs in
the cited paper. The reduction therefore gives NP-completeness of the
question, even on uniform subdivisions of cubic graphs with path length `q`.
The source and sink remain the designated original vertices.

The stronger result is an exact scaling law. If every edge is replaced by a
path of length `ℓ`, its coherently lifted orientation is safe under at most
`K` reversals exactly when the original orientation is safe under at most
`⌊K/ℓ⌋` reversals. This statement and the literal exactly-`q` reduction are
proved separately.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof library](lean/RobustOrientations/Main.lean).
- [Independent Palomar challenge](lean/palomar/RobustOrientations/Challenge.lean),
  [solution](lean/palomar/RobustOrientations/Solution.lean),
  [comparator configuration](lean/palomar/RobustOrientations/comparator.json),
  and [formalization metadata](lean/palomar/RobustOrientations/formalization.yaml).
- [Supplementary exhaustive checks](checks/verify.py).
- [Selection notes, indel-parsimony obstruction, and scope](docs/research-notes.md).

The package follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum`
layout. It is prepared for Palomar review; it has not been submitted.

## Exact statement and proof

In Lean, `n` is the number of new vertices per edge, so the replacement path
has length `n + 1`. `ExactlyRobust G d k` quantifies over reversal sets of
cardinality exactly `k`. `Robust G d k` quantifies over sets of cardinality at
most `k`. The main theorem is:

```lean
theorem exists_exactly_subdivision_iff (s t : V) :
    (∃ b : SubEdge E n → Bool,
      ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
      ExactlyRobust (subdivide G n) b (n + 1)) ↔
    (∃ d : E → Bool, ST G d s t ∧ Robust G d 1)
```

Every new vertex has degree two and is distinct from `s,t`. In an
st-orientation it must have both an incoming and an outgoing arc, so its two
path edges point consistently. Consequently every candidate st-orientation
of the subdivision is a coherent lift of a base orientation.

After a set `F` of arcs is reversed, let `B(F)` contain those original edges
whose entire replacement paths were reversed. Then `ℓ |B(F)| ≤ |F|`.
A partially reversed path has mixed directions and places no inequality
constraint on its endpoint ranks. A rational topological numbering for the
base orientation with `B(F)` reversed therefore extends to the entire
subdivision. Conversely, a bad base reversal set can be lifted by reversing
all edges of each of its paths. These two arguments give the scaling law.

For exactly `ℓ` reversals, reversing the whole path of a bad single base edge
uses precisely `ℓ` edges. Initial acyclicity handles the empty base reversal
set. No padding argument or identification of exact and at-most safety is
used. Such an identification would be false: reversing all three arcs of a
transitively oriented triangle leaves it acyclic, although reversing its
long arc alone creates a directed cycle.

## Formal scope

| Paper result | Lean declaration | Module |
| --- | --- | --- |
| At-most budget scaling | `robust_lift_iff` | `Main` |
| Exactly-`ℓ` scaling for an acyclic base | `exactly_lift_iff` | `Main` |
| Existence reductions with designated `s,t` | `exists_robust_subdivision_iff`, `exists_exactly_subdivision_iff` | `Main` |
| Ranks are equivalent to acyclicity on finite graphs | `ranked_iff_acyclic` | `Semantics` |
| Arbitrarily oriented replacement paths impose only uniform endpoint constraints | `ranked_subdivide_iff` | `Rank` |
| A mixed path permits arbitrary rational endpoint heights | `interpolate` | `Path` |
| Every candidate orientation is coherent | `bipolar_coherent` | `Subdivision` |
| Source and sink conditions are preserved | `bipolar_lift_iff` | `Bipolar` |
| Exact old and internal vertex incidences | `left_eq_old`, `right_eq_old`, `left_eq_inner`, `right_eq_inner` | `Subdivision` |
| Simplicity and exact construction size | `subdivide_simple`, `vertex_count`, `edge_count` | `Size` |

The finite reduction is unconditional: the solution does not assume the
desired orientation equivalence, a complexity result, or a graph gadget
property as a hypothesis. The graph is an explicit endpoint system, and the
paper's acyclicity condition is connected to the `Ranked` definition by a
proved finite-graph theorem.

The prior NP-completeness theorem, its stated identification of one-arc
safety with non-transitivity, and the standard encoding/NP-membership
arguments are **external complexity facts**, not Lean theorems. The
subcubic restriction follows from the proved incidence descriptions; the
development does not introduce a separate numeric degree predicate. These
boundaries are explicit in the paper and metadata. The result does not
claim hardness on unsubdivided cubic graphs or binary phylogenetic networks.

## Reproduction

Lean and Mathlib are pinned to `v4.37.0-rc1`. From `lean/`, with the pinned
toolchain installed:

```sh
lake exe cache get Mathlib.Data.Rat.Lemmas Mathlib.Data.Fintype.Prod Mathlib.Data.Finset.Prod Mathlib.Data.Fintype.Sum Mathlib.Algebra.Order.Ring.Unbundled.Rat Mathlib.Logic.Relation
lake build
python3 scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
```

The audit scans every declaration of the proof library and the Palomar
solution. It fails on `sorryAx` or any axiom other than `propext`,
`Classical.choice`, and `Quot.sound`. The independent challenge intentionally
contains theorem placeholders and is excluded from the solution audit.

Run the comparator separately from a fresh source-only checkout, without a
pre-existing `.lake` directory, with the pinned Lean toolchain's `bin` directory
on `PATH`:

```sh
lake env lake comparator --config=palomar/RobustOrientations/comparator.json
```

From this directory:

```sh
python3 checks/verify.py
latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=docs docs/paper.tex
```

The supplementary check covers **1,892 reversal-budget comparisons** and
**108 bipolar orientations**, and checks the distinction between exact and
at-most budgets. It is independent of the Lean proof and is not used by it.

### Validation performed

| Check | Result |
| --- | --- |
| All eight proof modules, directly compiled with pinned Lean and `autoImplicit=false` | Passed |
| Independent Challenge and all eight Solution theorems | Compiled; only the Challenge has intentional proof placeholders |
| Whole-library and Solution axiom audit | Passed, 142 declarations, standard Lean axioms only |
| Copied Challenge definitions | Exact synchronization passed |
| Supplementary exhaustive checks | Passed |
| Manuscript PDF | Five pages rendered and visually inspected |
| Sandboxed comparator from a clean source copy | Blocked before comparison: the host could not resolve `github.com` to materialize pinned Mathlib |

The [comparator log](docs/comparator-log.txt) records the failed environment
initialization. No comparator or NanoDa acceptance is claimed. The packaged
comparator must be rerun on a host that can fetch the pinned dependencies and
initialize the required sandbox before Palomar validation is reported.

## Provenance and review

Prepared with OpenAI ChatGPT. A separate agent compared the graph model,
exact-`q` statement, and reduction against the original paper and the draft;
it found no semantic gap. No human review or endorsement by the cited
authors is recorded. The initial older target, binary unit-cost indel
parsimony, remains open; the failed approach and reason for switching are
recorded in the research notes.
