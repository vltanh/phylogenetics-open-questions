# Proof map

The [paper](paper.pdf) uses the finite statements below. Each name belongs to `SparsePPS` in the indicated module. [Challenge](../lean/palomar/SparsePPS/Challenge.lean) declares the same goal under `SparsePPSChallenge`, and [Solution](../lean/palomar/SparsePPS/Solution.lean) invokes the implementation. The [Comparator list](../lean/palomar/SparsePPS/comparator.json) and [metadata](../lean/palomar/SparsePPS/formalization.yaml) use this order.

| Paper | Lean module | Declaration | Scope |
| --- | --- | --- | --- |
| Theorem 2 | [Lift](../lean/SparsePPS/Lift.lean) | `exact_elimination` | The native and reduced rational programs have the same feasibility thresholds in either integrality mode. |
| Theorem 2 | [Optimum](../lean/SparsePPS/Optimum.lean) | `half_integral_optimum` | The reduced fractional objective attains its minimum on the half-integral grid. |
| Theorem 2 | [Optimum](../lean/SparsePPS/Optimum.lean) | `additive_bound` | The upper-tree integer minimum bounds both native optima from below and one unit per reticulation suffices from above. |
| Theorem 2 | [Sharp](../lean/SparsePPS/Sharp.lean) | `one_hybrid_sharp` | The specified network has native fractional and integer minima two and three. |
| Theorem 1 | [Average](../lean/SparsePPS/Average.lean) | `average_transfer` | Conditional lost-leaf and reciprocal bounds transfer to the stated binary mean inequalities. |
| Theorem 2 | [Main](../lean/SparsePPS/Main.lean) | `native_minima` | All binary minima exist and satisfy the additive bound on every valid network. |
| Lemma 3 | [Fitch](../lean/SparsePPS/Fitch.lean) | `relaxed_tree_bound` | On a finite-alphabet tree a unit-mass relaxation pays at least the Fitch score and the number of mismatched leaf pairs. |
| Lemma 3 | [Fitch](../lean/SparsePPS/Fitch.lean) | `trace_fitch` | Fitch backtracking from an allowed state attains the free-root minimum. |
| Lemma 4 | [Trial](../lean/SparsePPS/Trial.lean) | `valid_count` | The eligible leaf pairs imply the stated lower bound on accepted pairs in the sparse regime. |
| Lemma 4 | [Trial](../lean/SparsePPS/Trial.lean) | `retry_weight` | Each valid proposal has equal probability after independent retries, with a separate probability of failure. |
| Theorem 5 | [Trial](../lean/SparsePPS/Trial.lean) | `pair_probability` | The mismatch probability under uniform finite labels is at least one half. |
| Theorem 5 | [Reciprocal](../lean/SparsePPS/Reciprocal.lean) | `reciprocal_law` | The reciprocal moment of a binomial count plus one has an exact formula. |
| Theorem 5 | [Reciprocal](../lean/SparsePPS/Reciprocal.lean) | `paired_bound` | Pairing and an additive error cap yield a relative mean bound conditional on a network. |
| Theorem 5 | [Process](../lean/SparsePPS/Process.lean) | `sparse_average` | The finite insertion process propagates a label bound affine in the number of lost upper leaves. |
| Lemma 6 | [Survival](../lean/SparsePPS/Survival.lean) | `acceptance_probability` | A single all-tip birth and death trial succeeds with probability at least two ninths. |
| Lemma 6 | [Height](../lean/SparsePPS/Height.lean) | `height_moment` | The exponential height moment weighted by acceptance is at most one plus the cube of the target tip count. |
| Lemma 6 | [Height](../lean/SparsePPS/Height.lean) | `accepted_height` | The mean height conditional on acceptance is bounded by the given logarithmic threshold plus a constant. |
| Theorem 1 | [Trial](../lean/SparsePPS/Trial.lean) | `experiment_transfer` | An affine risk bound in the height transfers to the accepted all-tip law. |
| Lemma 7 | [Fringe](../lean/SparsePPS/Fringe.lean) | `fork_test` | A pair present at a child and its parent cannot be separated by the other child. |
| Lemma 7 | [Fringe](../lean/SparsePPS/Fringe.lean) | `sibling_bound` | The size recurrence bounds full-set and pair-separation probabilities. |
| Lemma 7 | [Fringe](../lean/SparsePPS/Fringe.lean) | `sibling_product` | The product of the sibling nonseparation probabilities decays geometrically with path length. |
| Theorem 5 | [Expected](../lean/SparsePPS/Expected.lean) | `expected_pairing` | A mean additive cap controls the relative mean even if the error and the mismatch count are dependent. |
| Theorem 5 | [Expected](../lean/SparsePPS/Expected.lean) | `expected_average` | The finite insertion process propagates an affine bound on conditional mean error. |
| Lemma 8 | [Touch](../lean/SparsePPS/Touch.lean) | `first_hit` | At a possible receiver the fresh leaf proposals dominate the charge for a direct hit. |
| Lemma 9 | [Touch](../lean/SparsePPS/Touch.lean) | `stopped_transfer` | The stopped risk bound follows from the one-step charge and late-hit estimates. |
| Lemma 10 | [Touch](../lean/SparsePPS/Touch.lean) | `cohort_size` | The conditional second moment and exchangeability bounds control the mean descendant count of a child born at a specified split. |
| Theorem 11 | [Touch](../lean/SparsePPS/Touch.lean) | `harmonic_transfer` | Averaging a conditional risk bound by cohort gives a truncated harmonic sum. |
| Theorem 11 | [Touch](../lean/SparsePPS/Touch.lean) | `sublinear_rate` | The stopped insertion kernel and the cohort bounds imply the finite harmonic risk estimate. |

## Networks, scores and trees

[Defs](../lean/SparsePPS/Defs.lean) represents finite networks using natural-number vertices, directed arcs and Boolean observations. `Valid` specifies a rooted acyclic binary tree-child network without comparable reticulations. `NativeFeasible` pins every leaf to a unit vector. The charge-eliminated objective `NativeCost` uses rational coordinates. Section 2 derives it from the source charge variables and extends the rational optimum to the real LP by continuity.

[Shape](../lean/SparsePPS/Shape.lean) and [Mass](../lean/SparsePPS/Mass.lean) give the parent, path and total-mass properties. [Projection](../lean/SparsePPS/Projection.lean) bounds the separate positive deficits, and [Lift](../lean/SparsePPS/Lift.lean) activates the observed states. [Threshold](../lean/SparsePPS/Threshold.lean) and [Rounding](../lean/SparsePPS/Rounding.lean) give the shared-threshold averaging identities. The sharp example is an explicit network with specified native minima.

[TreeDefs](../lean/SparsePPS/TreeDefs.lean) uses finite alphabets on rooted trees with unary vertices allowed. `Relaxed` uses probability vectors and positive-part edge charges. `Backtrack` chooses a state in each Fitch set and matches the parent where possible. The paper identifies the upper tree in the network with this recursive structure, counts the disjoint pairs and gives the general-alphabet extension paying at most one change per lost tip. The exact native elimination theorem is binary.

## Simulation and score transfers

[LawDefs](../lean/SparsePPS/LawDefs.lean) describes a state by a natural number, with finite accepted pairs and a probability of success. The transition picks a uniform valid pair on success and otherwise stays put. `Regular` requires a rectangular bound on receiver costs and donor count, the eligible-pair lower bound on good states and a loss-increment bound. `LabelTest` includes the binomial histogram, the lower bound on the integer score and a pointwise error cap. [Expected](../lean/SparsePPS/Expected.lean) allows a conditional mean cap. [Process](../lean/SparsePPS/Process.lean) propagates the caps over requests. [Average](../lean/SparsePPS/Average.lean) gives a separate transfer under crossing, reciprocal and score assumptions.

Section 4 proves the graph facts supplying the proposal hypotheses, including persistence of reticulation descendants and the sum of receiver sizes. Section 3 uses independent labels to justify the binomial histogram. The integer and LP inequalities and the source approximation guarantee supply the score hypotheses. Theorem 1 in the paper combines these arguments, then averages over the initial tree. The formal Theorem 1 targets handle the binary finite-law averaging and the accepted affine height estimate. No target asserts that running an external simulator or ApproxPPS satisfies those hypotheses.

[HeightDefs](../lean/SparsePPS/HeightDefs.lean) specifies a single attempt using living depths, the running maximum and remaining births. Rejected outcomes have zero reward. [Survival](../lean/SparsePPS/Survival.lean) lower-bounds success and [Drift](../lean/SparsePPS/Drift.lean) bounds the expectation of the exponential potential. Theorem 1 uses the accepted mean by dividing by the success probability. The [source audit](../SOURCE_AUDIT.md) identifies this law with ideal independent events in Ngesh. The Yule estimate and asymptotic choices of the integer thresholds are paper deductions.

[FringeDefs](../lean/SparsePPS/FringeDefs.lean) specifies the full-set probability recurrence for a law on the cardinality of a Fitch set. It requires support between one and the alphabet size and uses independence and conditional uniformity via the merged-full formula. The paper derives that recurrence from exchangeability, uses the product bound on disjoint sibling subtrees and proves that an unnecessary mismatch requires a common pair along the path. It also counts external edges in the final displayed tree. These steps remain distinct from a formal verification of the source pseudocode.

## First touches

[Touch](../lean/SparsePPS/Touch.lean) uses the stopped chain with state zero denoting the start. The variables `touch` and `late` count distinct touched original vertices and the subset born at splits indexed by the given cohorts. The function `mass` sums the final sizes of the child subtrees at a split. The terminal function `f` is the conditional mean risk capped by one on the crossing event.

The induction bounds the drift of loss minus seven times the number touched, then charges the late counts using the truncated harmonic sum. The graph arguments for the first-hit inequalities, the geometric failure distribution, exchangeability of the living tips and the choice of the conditional score caps are manuscript arguments. The [history checks](../checks/touch.py) test path coverage, first-hit counts and actual lost leaves on explicit networks. They enumerate accepted labeled growth histories to compare descendant sizes with their conditional predictions.

## Reproduction

Run the [Lean checks](../lean/README.md) and the [package checks](../README.md). [Audit](../lean/scripts/Audit.lean) imports the implementation modules and Solution, applies `collectAxioms` to their declarations, permits only `propext`, `Classical.choice` and `Quot.sound`, and checks each target in the environment. Challenge is a separate statement file containing the proof placeholders.

The audit writes declaration dependencies to `lean/.lake/route_deps.tsv`. The [paper routes](paper_routes.tsv) list dependencies in the labelled proof environments. The [scope differences](route_differences.tsv) identify citations used in the paper to supply hypotheses of the formal transfers.

The [rational tests](../checks/verify.py) enumerate the small one-insertion laws, and [probability tests](../checks/estimates.py) compare accepted height distributions, recompute eligibility in a modified graph, check pair counts and compare direct enumeration of fixed-state pairs to the sibling product bound. The native LP and integer comparisons are numerical tests independent of the Lean proofs.
