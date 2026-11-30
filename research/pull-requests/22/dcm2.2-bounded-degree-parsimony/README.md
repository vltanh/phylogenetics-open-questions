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

## Sharp tractability boundary on the same tree family

The new exact algorithm accepts **arbitrary binary characters**, including all
endpoint states and all local leaf patterns. A variable is active for a character
when both its pendant cherries are homogeneous. A mixed cherry makes its local
resolution irrelevant to the entire Fitch message.

Each active variable consumes at least two differences from the fixed background.
Therefore every character at Hamming distance **at most three** has at most one
active variable. Such a profile has the exact separable objective

```text
score(ρ) = constant + sum_v Q_v(ρ(v)),
```

where each `Q_v` has only three entries. Three Fitch runs per character compute
its entries; then choosing a minimum at every variable yields an optimal
refinement in `O(n(m+1))` time and `O(n)` working memory for streamed characters.
The same algorithm accepts every profile with at most one active variable per
character, even when its Hamming radius is larger.

Together with the reduction, this gives a **radius-three/radius-four boundary**
on the specific family `U_n` and its mixed-cherry background: radius three is
tractable for every binary profile, while radius four is NP-complete even for
balanced characters. No such boundary is asserted for arbitrary degree-four
topologies and arbitrary reference characters.

The executable [radius solver](checks/radius_solver.py) returns an optimal score
and local resolution choices. Its correctness is covered by the Lean optimizer
and ancestry/refinement equivalence; runtime is a conventional algorithm analysis.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean project](lean/) using Lean `v4.37.0-rc1`, with no Mathlib dependency.
- [Independent Palomar Challenge](lean/palomar/OPR/Challenge.lean),
  [Solution](lean/palomar/OPR/Solution.lean),
  [comparator configuration](lean/palomar/OPR/comparator.json), and
  [formalization metadata](lean/palomar/OPR/formalization.yaml).
- [Independent ancestral-state enumeration](checks/ancestral_audit.py).
- [Exact unary/radius-three solver](checks/radius_solver.py).
- [Independent arbitrary-character ancestral audit](checks/radius_audit.py).

## Run the exact solver

```sh
python3 checks/radius_solver.py checks/example-radius.json --witnesses
```

The example has one unresolved vertex and three characters; its optimum is six
changes. The output includes an optimal local resolution, each site score, the
three costs at every variable, the resolved tree, and an attaining ancestral
state at every node of every character.

Input strings list `L`, then `A_v0,A_v1,B_v0,B_v1` for variables in order, then
`R`. The reference string is `0 + 0101*n + 1`. The solver checks the stronger
unary promise directly and reports whether the radius-three promise also holds.
It rejects a character with more than one active variable; it does not silently
apply the algorithm outside the proved scope. The current JSON interface stores
the input matrix, so total process storage includes `O(nm)` input data. The
optimization itself uses `O(n)` additional counters.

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
| Arbitrary-character influence and Hamming radius | `passive_resolve`, `site_agree_active`, `active_distance_bound` |
| Exact unary objective and explicit coordinatewise optimum | `profile_decomposition`, `optimizeProfile_correct` |
| Complete decision algorithm with arbitrary refinements and ancestral assignments | `unary_refinement_decision`, `radius_three_decision` |

`OPRFeasible` quantifies an arbitrary legal binary refinement and an explicit
ancestral-state assignment for each character. It does not define feasibility
using either the score formula or the three chosen modes. Refinement is defined
by arbitrary binary vertex expansions; the three-shape classification is proved.
`BinaryOPRFeasible` extends the same semantics to arbitrary binary profiles, and
`radius_three_decision` equates that predicate with a test of the computed optimum.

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
python3 checks/radius_solver.py --self-test
python3 checks/radius_audit.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The independent Python check constructs adjacency lists and minimizes changed
edges by exhaustive ancestral-state enumeration. It covers all 91 combinations
of clause patterns and local choices with zero, one, or two variables. It never
calls Fitch's recurrence. The separate radius audit checks 22,102 arbitrary
character/refinement pairs, 1,498 unary characters and 400 profile optima. It covers
all binary characters for up to two variables and every radius-three character
for three variables, by enumerating every ancestral assignment and counting
changed edges. The Lean proofs cover arbitrary finite lists.

The Challenge's theorem holes are intentional submission statements. The Solution
and proof library must have no holes or nonstandard axioms. The copied-definition
check and the axiom audit make this distinction explicit.

| Validation performed | Result |
| --- | --- |
| Complete Lake build, including Challenge and Solution | Passed, 29 jobs |
| Axiom audit over all 888 project declarations | Passed; standard Lean axioms only |
| Independent Challenge definition synchronization | Passed |
| Metadata schema and nine theorem-name mappings | Passed |
| Independent ancestral-state enumeration | Passed, 91 reduction cases |
| Arbitrary-character ancestral audit | Passed, 22,102 pairs and 400 profile optima |
| Executable solver versus independent Sankoff DP | Passed, 1,498 characters, 21,526 refinement scores and 120 profiles |
| Manuscript PDF | Eight pages rendered and visually inspected; no LaTeX warnings |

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
