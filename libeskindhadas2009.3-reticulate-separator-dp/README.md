# Exact per-order scoring for reticulate cophylogeny

**Result status: Partial.** The exact per-host-timing scorer, association witnesses, constructive scope bound and bounded host-date heuristic are supplied. Broader host-timing search guarantees and practical performance remain open.

Question: **libeskindhadas2009.3** (2009, Section 5, p. 115).

This research draft supplies the exact fixed-host-time scoring step needed to
run the original host-order metaheuristic when the parasite is also a network.
Every parasite vertex, including a vertex with several parents, has one shared
host-edge/time state. Concrete event factors enforce the original local rules;
bucket elimination returns an optimum and an association certificate.

For maximum state-domain size `D`, maximum parasite outdegree `d`, and `r`
parasite vertices with at least two parents, the explicit reverse-topological
order with reticulations retained has buckets of size at most `r + d + 1`.
Thus the runtime is `poly(input) * D^(r+d+1)`, or `D^(r+3)` times a polynomial
for binary parasites. A minimum-fill order can be substantially smaller in a
particular instance. For fixed `d` this is an XP bound in `r`, not an FPT
claim with sole parameter `r`.

The contribution is the concrete reticulate-cophylogeny compiler, exact
extension of the scoring primitive, constructive scope bound, and working
solver. Bucket elimination itself is established work, explicitly credited to
Dechter (1999). The literature audit is bounded; priority is not certified.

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
python3 checks/verify.py
```

Python 3.10 or later suffices; no external Python package is needed by the solver
or computational checks. The example has reticulations in both networks and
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

## Files and verification

- `docs/paper.tex`, `docs/paper.pdf`: paper with complete mathematical proofs.
- `lean/ReticulateDP/`: concrete host paths, distances, event semantics, compiler,
  exact elimination, witnesses, scope bridge, and constructive reticulation bound.
- `lean/palomar/ReticulateDP/`: independent challenge statements, solutions,
  comparator configuration, and schema-v0.4 metadata.
- `checks/verify.py`: independent path-enumeration evaluator and global exhaustive
  checks, including host switches, empty domains, endpoint policies, and shared
  reticulations.
- `SOURCE_AUDIT.md`: source fidelity, novelty boundaries, and parked selection work.
- `VERIFICATION.md`: proof coverage and checks actually performed.
- `submission.zip`, `MANIFEST.sha256`: deterministic Palomar-ready source bundle.

**Status:** complete source-reviewed Lean proof draft. No Lean compilation,
kernel replay, comparator execution, or external proof review is claimed.
Intentional challenge holes occur only in the independent challenge file;
the solution and mathematical library have no admissions.
