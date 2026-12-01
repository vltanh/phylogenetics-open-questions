# Verification status

## Mathematical and source review

The manuscript and Lean definitions were checked against the original article's
event-map definitions, fixed-host-time loss formulas, fork admissibility,
contemporaneous switching, and tip initialization. The endpoint policy and
the separation of admissibility paths from shortest-distance scores are
explicit in every deliverable. Bucket elimination is credited as background.

The scope proof uses the actual parasite parent relation. It derives the
unique-parent property outside the set of vertices of indegree at least two,
proves the family-scope invariant for an explicit descending topological
schedule, and bridges this scope calculation to numerical-factor elimination.
No unproved decomposition-width oracle is assumed.

## Computational checks actually run

`python3 checks/verify.py` compares the executable optimizer with an
independent evaluator that enumerates all directed host paths, all first-edge
injections, and all global associations on small instances. It covers:

- 27 instances, including reticulation in both histories;
- 6,371 global state assignments;
- 102 elimination runs with different variable orders;
- arbitrary nonnegative cost vectors, zero costs, singleton and nonsingleton
  windows, required switches, empty domains, and strict event ordering;
- both endpoint policies;
- source scoring versus fork-path certificate distinctions;
- the `r + d + 1` bucket bound for the constructive order;
- a bounded host-date improvement search.

The independent evaluator shares only the input representation with the
solver's local arithmetic; it uses path enumeration and injection enumeration
where the solver uses BFS distances and matching. Test counts are diagnostic,
not a proof for arbitrary inputs. Results are in `checks/results.json`.

## Lean scope and limits

The proof-bearing library contains complete source drafts for all new
mathematical claims in the paper: literal path-distance minima, landing minima,
local factorization, guarded-domain equivalence, exact elimination and
backtracking witnesses, concrete scope bridges, reticulation schedule bounds,
and state-table cardinalities. Operational runtime follows from these finite
scope/cardinality bounds and the described loops; a machine-level complexity
semantics is not formalized.

**No Lean compilation or kernel check was run**, as requested. Source review
can miss syntax or elaboration errors. A no-admission scan is not a kernel
verification. The independent challenge intentionally contains one `sorry`
per target statement; the library and solution contain none.

The package generator checks exact statement-header equality between challenge
and solution, regenerates the axiom-audit script and comparator configuration,
validates metadata against the provided schema v0.4, writes SHA-256 hashes,
and verifies archive bytes. Comparator and NanoDa are configured but have not
been executed. The final PDF is compiled from the included TeX and visually
inspected. Check `checks/static-report.json` for the exact recorded outcomes.
