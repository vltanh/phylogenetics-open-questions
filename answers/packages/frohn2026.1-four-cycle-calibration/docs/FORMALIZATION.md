# Proof map

The [TeX manuscript](paper.tex) uses the labels below. The [metadata](../lean/palomar/FourCycleCalibration/formalization.yaml) assigns each Comparator target to a label. Proofs are in the namespace `FourCycleCalibration` under [lean/FourCycleCalibration](../lean/FourCycleCalibration). Wrappers use `FourCycleCalibrationChallenge`.

## Local decisions and CFN ambiguity

| Label | Module | Main statement |
| --- | --- | --- |
| `lem:model` | [Model](../lean/FourCycleCalibration/Model.lean) | Finite site-law normalization, root marginalization, correlations, product formulas and strict gaps |
| `thm:phase` | [Phase](../lean/FourCycleCalibration/Phase.lean) | Log comparisons and all source decisions, including equality |
| `thm:failure` | [Phase](../lean/FourCycleCalibration/Phase.lean) | Symmetric family, strict region and the rational wrong singleton |
| `lem:error`, `thm:repair` | [Repair](../lean/FourCycleCalibration/Repair.lean) | Product errors, order statistics and split certificates under the stated promises |
| `prop:risk` | [Risk](../lean/FourCycleCalibration/Risk.lean), [Parity](../lean/FourCycleCalibration/Parity.lean) | Finite event bounds with coordinate tails supplied |
| `prop:dna` | [DNA](../lean/FourCycleCalibration/DNA.lean) | Character projections, JC kernels, distance correction and gap scaling |
| `thm:collision` | [Triangle](../lean/FourCycleCalibration/Triangle.lean) | Pair marginal equality, separate fourth moments and obstruction to pair decoding |
| `thm:parity` | [Parity](../lean/FourCycleCalibration/Parity.lean), [Triangle](../lean/FourCycleCalibration/Triangle.lean) | Fourth moments and calibrated score |
| `thm:fullcollision` | [FullCollision](../lean/FourCycleCalibration/FullCollision.lean) | Star criterion, positive pendant construction, ambiguity at any finite alignment length and two-label common-law risk bound |

The local positive-edge models are explicit finite kernels. The attachment and displayed splits are justified in the manuscript. The finite risk inequality applies to normalized masses and a deterministic label function. Averaging over an independent random seed, grafting the same subtree and applying the law of large numbers are mathematical arguments outside these declarations.

## Global DNA bound

The interfaces in [GlobalDefs](../lean/FourCycleCalibration/GlobalDefs.lean) use indices in the binary group squared. An `Entry` stores the first three characters of a balanced tuple. The last is their sum. `Scan.same` selects the fourth moment and the two pair moments of a split. For an order of leaves A,B,C,D testing AC|BD, `Scan.probe` selects the frequency tuple (s,t,s+r,t+r) in that order, permuted back to the stored order. The probe index includes the order, the permutation of the nonzero characters and the Boolean mode interchanging the second index with the connector index. The configuration is common to all quartets in their local coordinates.

| Label | Proofs | Inputs and conclusions |
| --- | --- | --- |
| `lem:balanced` | [Mixed](../lean/FourCycleCalibration/Mixed.lean), [Moments](../lean/FourCycleCalibration/Moments.lean) | `sign_multiplicative` and `displayed_moment` derive the independent-increment formula for any supplied edge incidence masks, conditional on the root. `representative_width` averages a lower bound over a probability vector on switchings, assuming at most D active edges per entry. |
| `lem:scores` | [Margins](../lean/FourCycleCalibration/Margins.lean) | `crossing_signal`, `cycle_signal` and `cycle_budget` give the ordinary connector and four-cycle bounds. |
| `thm:mixed` | [Mixed](../lean/FourCycleCalibration/Mixed.lean), [Margins](../lean/FourCycleCalibration/Margins.lean) | `mixed_bridge_zero` cancels separable sums. `mixed_endpoint` isolates the endpoint in either port order. `triangle_signal` and `triangle_budget` bound its nonzero contrast. `shape_margin` combines the cases. |
| `lem:estimation` | [Errors](../lean/FourCycleCalibration/Errors.lean) | `empirical_log_bound`, `mixed_error`, `margin_identifies` and `reliable_width` prove unique acceptance for accurate, sufficiently wide tables. |
| `thm:global` | [Errors](../lean/FourCycleCalibration/Errors.lean), [Sampling](../lean/FourCycleCalibration/Sampling.lean) | `correct_prefix` proves existence of a first complete prefix and correctness of every output at that prefix. `all_moments_tail` uses Mathlib bounded-variable concentration and finite unions. `global_sequence` bounds the probability of failure. `sufficient_sites` supplies the tolerance inequalities at the stated length. `calibrated_sequence` substitutes the arc and width bounds and sets the tolerance from the failure probability and sample size. |

### Inputs to the global theorem

* The manuscript constructs `Shape` by pruning a tree of blobs. A cycle supplies the normalized log scores of X, Y and Z. A true bridge supplies a zero matching score and additive log factorizations on the corresponding probes. Each false bridge supplies either the ordinary connector formula or a `TriangleEnd` with ordered ordinary-arc fidelities. The inequalities on the arc products use the budgets above. The group indices and leaf orders are local coordinates. Lean accepts the factorization data as premises and proves their quantitative consequences.
* The population table is a parameter. The paper identifies its entries with the expectations of the site signs and uses independence across sites. The Lean input states measurability, the means and independence across sites for each fixed entry separately. No independence across entries or quartets is needed. The global theorem takes the representative width lower bound supplied by the displayed-tree argument. In the paper the lower bound follows because no off-subtree edge is active.
* `CompleteAt` and `FirstAt` specify threshold prefixes including every width tie and requiring unique profile acceptance. The decoder relation receives an included set and an assignment of profiles. Its soundness hypothesis requires that on correct included profiles any returned object is the target. Its sufficiency hypothesis permits the target when the true assignment is supplied on a set containing the nonempty representative set. The mathematical decoder reads only included profiles. The graph instantiation uses the published dyadic rules and representative theorem, and the reconstruction argument in the manuscript.
* The combinatorial graph reductions, source interpretation, asymptotic regimes, exact choice of target network and Python execution are outside the Lean model. The paper uses parameters on the semi-directed graph before suppressing parallel cycles. The sample theorem needs their numerical consequences only.

See [verification](../VERIFICATION.md) for the axiom audit, executable checks and Comparator.
