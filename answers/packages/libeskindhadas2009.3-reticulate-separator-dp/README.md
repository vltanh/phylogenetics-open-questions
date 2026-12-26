# Exact per-order scoring for reticulate cophylogeny

This draft answers the heuristic question **libeskindhadas2009.3** (2009,
Section 5, p. 115) with a bounded host-date search for pairs of reticulate
networks. It scores each candidate timing exactly. Every parasite vertex,
including a vertex with several parents, has one shared host-edge/time state.
Concrete event factors enforce the original local rules. Bucket elimination
returns an optimum and an association certificate.

For maximum state-domain size `D`, maximum parasite outdegree `d`, and `r`
parasite vertices with at least two parents, the explicit reverse-topological
order with reticulations retained has buckets of size at most `r + d + 1`.
Thus the runtime is `poly(input) * D^(r+d+1)`, or `D^(r+3)` times a polynomial
for binary parasites. An empty domain is detected during preprocessing.
A minimum-fill order can be substantially smaller in a
particular instance. For fixed `d` this is an XP bound in `r`, not an FPT
claim with sole parameter `r`.

The compiler and constructive scope bound specialize Dechter's bucket
elimination to the reticulate cophylogeny event model.

## Scoring and endpoint conventions

The main objective reproduces the explicit shortest-distance formulas of
Libeskind-Hadas and Charleston (2009), Section 3.1. Distinct first host arcs
are an additional codivergence admissibility test. The route used to establish
that admissibility need not be the independently shortest route used for
scoring. Output distinguishes `branch_routes` from `shortest_route`; it does
not assert that one joint routing realizes every charged shortest distance.

The `degree` endpoint policy extends the source's degree-compatible event
rule to one-child parasite reticulations. The optional `divergence` policy
requires at least two outgoing host arcs at an endpoint. They agree for a
parasite tree whose internal vertices have at least two children. All exactness
and scope results apply to either policy.

## Run the solver

```sh
python3 solver/reticulate_dp.py solver/example.json
python3 solver/reticulate_dp.py solver/example.json --order reticulations_last
python3 solver/reticulate_dp.py solver/example.json --search 20
```

The solver uses the Python 3.10 standard library. The example has reticulations in both networks and
optimum 3. `solver/example-output.json` records its complete certificate.

Input supplies dated host vertices, host arcs, parasite child lists, integer
parasite windows, a tip map, and four nonnegative integer costs in the order
codivergence/duplication/switch/loss. Nonnegative rational costs can be scaled
to integers. Times are enumerated explicitly; the source model bounds the time
grid by the combined number of vertices. For arbitrarily large binary-encoded
times the implementation is not claimed polynomial in their bit length.

`--search` runs a bounded best-improvement search over valid adjacent host-date
swaps, preserving tip dates and any supplied host windows. Every candidate is
scored exactly, including parasite reticulations. The outer search makes no
claim of global optimality over host timings.

## Manuscript and Lean

The [manuscript](docs/paper.pdf) gives the event-map model, the exact compiler
and reconstruction proofs, and the scope and running-time analysis.
Run `lake build` from `lean/`. Lean, NanoDa and verified Con-Ron accepted all 34
[Palomar targets](lean/palomar/ReticulateDP/comparator.json) for the concrete
host losses, event factorization, exact elimination, association witnesses,
domain pruning, full schedule, and table bounds.

The [standalone archive](submission.zip) contains the manuscript, solver, and
Lean package. Verify its digest with `sha256sum -c submission.sha256`.
