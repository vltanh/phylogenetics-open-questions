# Verification record

Research and integration review, 29–30 November 2026. The claimed result
has 20 locally verified Lean targets.

## Independent numerical validation

Command: `python checks/verify.py`, fixed seed `20261129`.

The expected score is computed by enumerating all incoming-arc switchings,
suppressing unary vertices, and evaluating **every allowed rooting** with a
separate direct lowest-common-ancestor implementation. The oracle does not
reuse dynamic-programming values. Network inputs are binary tree-child.

| Check | Passed count |
|---|---:|
| Random network instances | 240 |
| Per-root relaxation lower bounds | 3,133 |
| Regular certificates realized by a completion | 1,048 |
| Displayed-tree scores used by exhaustive checking | 16,074 |
| Exact weighted common-tree optima | 240 |
| Instances requiring conflict branching | 129 |
| Instances with restricted root sets | 80 |
| Instances with at least one zero weight | 105 |
| Cross-gene conflicts despite individually regular witnesses | 3 |

The random cases include repeated and missing species labels, rational
weights, and up to four reticulations. Every instance checks the exact
`2|E(G)||V(N)|` message-cell count and the `2^(r+1)-1` search-call bound.
The largest checked search had 31 nodes and 93 per-gene DP calls. The
separate 300-leaf gene / 175-vertex network schedule used exactly 208,950
cells. Machine-readable results are in `checks/results.json`.

The runnable example is one of the cross-gene conflict cases; expected
output is stored in `solver/example-output.json`. Finite checks corroborate
the implementation, not the universal mathematical statements.

## Source review

The recurrence, DC convention, traceback usage rules, lower-bound theorem,
and certificate theorem were checked against the full 2022 primary paper.
A second research agent reviewed the manuscript, Lean modules, and solver,
confirmed the source semantic citations, and requested the combined
`regular_joint_optimality` theorem now included. No human line-by-line
review is claimed.

The Lean draft has been checked at source level for its statement/proof
correspondence, complete proof bodies, explicit semantic prerequisites,
and absence of solution admissions and custom axioms. Static package
checks compare every selected theorem statement and the copied definitions
between independent Challenge and Solution modules.
The metadata also validates against the published formalization.yaml v0.4
JSON schema (downloaded during the review).

The pinned build passed after proof adjustments to the subtree induction,
the weighted optimum calculation and the Boolean branch proof. The bundled
audit reported the 20 targets' axiom dependencies. A separate audit checked
777 declarations across the library and standalone Solution and found only
`propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepted
every target with Lean's default kernel. NanoDa replay and external
submission remain pending.

## PDF

The PDF can be built with:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
```

The integration review rebuilt the PDF with Tectonic and visually inspected
each page for legibility of equations, references and page boundaries.

## Package integrity

`python checks/package.py` regenerates Palomar source files and a
deterministic ZIP, writes SHA-256 hashes, and records its checks in
`checks/package-results.json`. `--check` verifies an existing package
without overwriting it. These checks are static and never invoke Lean.
