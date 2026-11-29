# Degree-four optimal parsimony refinement

An exact reduction answering catalogue questions **dcm2.2** (1999) and
**wu2008.2** (2009), with a draft manuscript and a Lean/Palomar package.

## Result

For a clause list on `n` distinct Boolean variables, construct a tree with
`4n + 2` distinct taxa and maximum degree four. The unresolved vertices form
one path, with two fixed pendant cherries at each variable. The tree topology
depends only on `n`; the clauses determine binary characters on its leaves.

For every local resolution assignment `ρ`, the score is exactly

```text
parsimony score = explicit baseline B + clauses unsatisfied by ρ.
```

All binary refinements are covered. The third, neutral resolution at a variable
can be replaced by a Boolean choice without increasing the score. Consequently,
for every nonnegative budget `k`,

```text
some Boolean assignment falsifies at most k clauses
  iff
some binary refinement admits ancestral assignments with cost at most B + k.
```

Every character is balanced: it has `2n + 1` zeros and `2n + 1` ones. Its Hamming
distance from the common all-mixed-cherry background is exactly twice its clause
size. Thus the standard NP-completeness of MAX-2-SAT gives NP-completeness of
the decision problem even when every character is within distance **four** of
this common background. The 3-SAT specialization gives NP-completeness of
attaining the explicit baseline itself with distance at most **six**.

The baseline is particular to this reduction. It is not the perfect-phylogeny
lower bound, and the affine score identity alone gives no multiplicative
approximation hardness for the total score.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean project](lean/) using Lean `v4.37.0-rc1`, with no Mathlib dependency.
- [Independent Palomar Challenge](lean/palomar/OPR/Challenge.lean),
  [Solution](lean/palomar/OPR/Solution.lean),
  [comparator configuration](lean/palomar/OPR/comparator.json), and
  [formalization metadata](lean/palomar/OPR/formalization.yaml).
- [Independent ancestral-state enumeration](checks/ancestral_audit.py).

## What Lean proves

All declarations below are in namespace `OPR`.

| Mathematical claim | Representative declarations |
| --- | --- |
| Fitch score is the attained minimum over explicit ancestral assignments | `fitch_lower`, `fitch_attains`, `fitch_isLeast` |
| Suppressing the auxiliary degree-two root preserves that minimum | `unrooted_fitch_isLeast` |
| Exact single-character and total score identities | `tree_fitch_score`, `profile_score` |
| Every legal binary port expansion is represented, up to child swaps | `valid_shape_classification`, `all_refinements`, `tree_refines` |
| Completing neutral choices never worsens the score | `completion_score_le` |
| Every error budget matches actual refinement and ancestral-state feasibility | `refinement_budget_iff`, `sat_to_OPR` |
| SAT is equivalent to attaining the baseline | `satisfiable_iff_OPR` |
| Distinct leaves, degree at most four, linear topology, polynomial matrix size | `skeleton_leaves_nodup`, `maximum_degree_four`, `input_vertex_count`, `output_matrix_entries` |
| Balanced characters and exact common-background Hamming distance | `balanced_character`, `character_distance_formula` |

`OPRFeasible` quantifies an arbitrary legal binary refinement and an explicit
ancestral-state assignment for each character. It does not define feasibility
using either the score formula or the three chosen modes. Refinement is defined
by arbitrary binary vertex expansions; the three-shape classification is proved.

The standard NP-completeness of 3-SAT and MAX-2-SAT, the conventional encoding
cost, and the polynomial certificate verifier are external complexity arguments
in the manuscript. This package formalizes the complete finite combinatorial
reduction and its stated promises; it does not define Turing machines or NP.

## Reproduce

From `lean/`:

```sh
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/OPR/comparator.json
```

From this directory:

```sh
python3 checks/ancestral_audit.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The independent Python check constructs adjacency lists and minimizes changed
edges by exhaustive ancestral-state enumeration. It covers all 91 combinations
of clause patterns and local choices with zero, one, or two variables. It never
calls Fitch's recurrence. The Lean proofs cover arbitrary finite lists.

The Challenge's theorem holes are intentional submission statements. The Solution
and proof library must have no holes or nonstandard axioms. The copied-definition
check and the axiom audit make this distinction explicit.

| Validation performed | Result |
| --- | --- |
| Complete Lake build, including Challenge and Solution | Passed, 27 jobs |
| Axiom audit over all 736 project declarations | Passed; standard Lean axioms only |
| Independent Challenge definition synchronization | Passed |
| Metadata schema and six theorem-name mappings | Passed |
| Independent ancestral-state enumeration | Passed, 91 cases |
| Manuscript PDF | Six pages rendered and visually inspected |

### Palomar execution limitation

The normal sandboxed comparator cannot initialize its network namespace on this
execution host (`bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation
not permitted`). No sandbox relaxation is used. The Challenge, Solution, metadata,
and comparator configuration are supplied, but sandboxed comparator/NanoDa
acceptance must be checked on a compatible host before submission. This is
separate from Lean's verification of the library and Solution.

## Literature and review status

The manuscript cites the original DCM2 and Wu–Moulton–Steel questions. It also
records a conflicting “solved” marker in Steel's July 2018 challenges list,
which cites the 2009 paper. That paper's algorithm is parameterized by character
count and state count, and its discussion explicitly asks about degree four.
Publication priority remains subject to human literature review; the repository
entry should be treated as a verified reduction with a draft claim of resolution.

The-Anh Vu-Le directed the project. OpenAI ChatGPT developed and cross-reviewed
the construction, proofs, checks, and manuscript. No author endorsement,
independent human review, or Palomar submission is claimed.
