# Verification guide for signed inversion moments

The [manuscript](paper.pdf) uses signed permutations on a circle with \(n\ge 2L\) and \(L\ge1\). A class vector \(\eta\) has a nonnegative entry for each inversion length, measured in expected events per start. The tree calculation fixes a common ancestral order and gives each outgoing arm a list of such vectors. Entries may vary independently among edges, including zeros.

## From the model to Lean

[ProcessDefs](../lean/InversionMoments/ProcessDefs.lean) indexes positions and signs by marker. `Order n` is a map from `Fin n` to `Fin n × Bool`. Sign `true` means positive. `isOrder` requires the position map to be bijective. Class index \(j\) denotes length \(j+1\). In [Defs](../lean/InversionMoments/Defs.lean), `kernel` is \(A_\ell\), `pathHeight` is \(B_P\) and `expectedMoment` is the exponential formula of Theorem 1.

[EditDefs](../lean/InversionMoments/EditDefs.lean) uses marked sequences of starts and lengths. Only positive-probability marks are permitted. `bestCost` requires both an attaining history and a lower bound over every feasible history. Its minimum exists on reachable pairs for \(n\ge2\), and symmetry uses \(L\le n\). The cost orders histories by their products of mark probabilities. Comparing event counts in a probabilistic model requires the count law as well.

`randomEvent` averages over the start and then the length. At zero total exposure it acts as the identity. `repeatEvents` iterates this operator. `edge` takes its Poisson mixture and `along` composes the mixtures along an arm. `pathMean` averages over the descendants on both arms from the same starting order. The independent-clock interpretation of this conditional model follows from Poisson superposition in the manuscript.

The latent moment `moment` uses the original coordinates. [GaugeDefs](../lean/InversionMoments/GaugeDefs.lean) defines the observable `magnitude` after a relative orientation choice. A fixed marker resolves ties. The implementation uses the least absolute label. Reversing the order of a tuple and toggling the signs reflects positions by \(p\mapsto n-1-p\). In Lean this is `flipOrder` followed by a rotation. The latent expectation in Theorem 1 precedes alignment, magnitudes and flooring.

## Public results

The [Solution](../lean/palomar/InversionMoments/Solution.lean) uses the namespace `InversionMomentsChallenge`. The [Challenge](../lean/palomar/InversionMoments/Challenge.lean) imports only the shared definitions and their dependencies.

| Paper | Lean targets | Scope |
|---|---|---|
| Section 1 | `inversion_involutive`, `order_preserved` | Signed reversals and bijective positions |
| Section 1 | `event_normalized`, `cost_probability`, `cost_order` | Mark law for positive total exposure and costs of permitted histories |
| Section 1 | `best_exists`, `best_symmetric`, `best_triangle`, `best_positive` | Minimum weighted edit cost on reachable coordinate orders |
| Section 1 | `orbit_exists` | Attained minimum for reading classes joined by a permitted history |
| Theorem 1 | `interval_character_average`, `poisson_normalized`, `edge_mean`, `path_moment` | Uniform start, normalized count law, Poisson eigenfunction sum and full path mean |
| Theorem 1 | `design_isUnit`, `exposure_identifiable` | Square design at distinct cosines and uniqueness from exact means |
| Section 2 | `reading_invariant`, `orientation_good` | Arbitrary shifts, signed reflections, ties and positive latent zero-frequency signal |
| Theorem 2 | `logarithmic_recovery_bound` | Deterministic exposure error for a specified left inverse and a uniform moment deviation bound |
| Theorem 3 | `class_reconstruction`, `total_reconstruction`, `path_dft` | Exact cosine inversion for the assumed support and for the Poisson path means |
| Theorem 3 | `projection_error`, `estimate_from_readings` | Stability for average and zero-frequency errors, including alignment on arbitrary readings |
| Theorem 4 | `jump_bound`, `path_variance` | Single interval bound and second moment minus squared mean for a bijective ancestral order |
| Section 5 | `quartet_recovery`, `exposure_edge_error` | Strict four-point comparison and edge estimates for a quartet, plus internal class estimation on a known topology |
| Section 5 | `length_probability_error` | Positive estimated mass and a bound on the sum of absolute probability errors after clipping and truncation |
| Theorem 5 | `history_arms`, `isolated_lower`, `sparse_cost_bound` | Reverse-arm concatenation, first-touch lower bound on history length and cost bounds over all readings |
| Theorem 5 | `conditional_crowds`, `sparse_risk`, `sparse_limit` | Mean nonisolated count, finite absolute risk and normalized mean absolute convergence |

## Reading the bounds

[Stability](../lean/InversionMoments/Stability.lean) bounds the square-system error for complex data within \(\varepsilon\) of the expected moments. It assumes \(0<c\le e^{-2B_P}/2\) and \(0\le\varepsilon<e^{-2B_P}/2\). Its parameter `B` bounds absolute row sums of the left inverse. Positive latent \(Z_0\) makes the aligned magnitudes equal the latent ones, so the lemma applies to the latent data even for rotated observations. The discrete choice of frequencies and probabilistic deviation estimate are in the paper.

[Projection](../lean/InversionMoments/Projection.lean) recovers each class as a difference of coefficients. `cosinePart` is zero at indices \(d\ge L\), including potential aliases at \(n=2L\). [Inference](../lean/InversionMoments/Inference.lean) bounds the error for the nonnegative classes and the separately clipped total by \((2a+b/2)/c\). Here \(a\) bounds the average complex deviation, \(b\) bounds the zero-frequency deviation, \(b<e^{-2B_P}\) and \(0<c\le e^{-2B_P}\).

[VarianceDefs](../lean/InversionMoments/VarianceDefs.lean) gives real averages over the marks, counts and arms. `squaredMean` averages the squared norm of the moment. The lemma `flat_step` in [Jump](../lean/InversionMoments/Jump.lean) expands the positive-rate complex step as a single weighted sum over the same marks. [SecondStep](../lean/InversionMoments/SecondStep.lean), [SecondCount](../lean/InversionMoments/SecondCount.lean), [SecondEdge](../lean/InversionMoments/SecondEdge.lean) and [SecondPath](../lean/InversionMoments/SecondPath.lean) bound the second moment given a mark law, a count, a Poisson edge and a pair of paths. The resulting variance bound is \(8\sum_\ell\ell^2\eta_{P,\ell}/n\). The identification of variance with expected squared deviation uses the elementary expansion about the mean.

[Quartets](../lean/InversionMoments/Quartets.lean) assumes pairwise errors bounded by \(R\) and central path length \(t>2R\) for the strict comparison and the joint internal and pendant estimates. The internal class bound also holds without a separation hypothesis. For an individual class on a known topology the pendant bound follows by the triangle inequality in the manuscript. [Probabilities](../lean/InversionMoments/Probabilities.lean) takes component errors at most \(e\). If \(D=Ke+B/(K+1)<\tau\), the normalized clipped estimates restricted to lengths through \(K\) have total absolute error at most \(2D/\tau\).

The isometry argument for the reading-orbit metric, count and moment concentration, simultaneous confidence statements, assembly of a tree from quartets, cited neighbor-joining guarantee, per-start log cost error and asymptotics of the moment estimators are manuscript arguments. The probability bounds depend on the unknown exposures.

## Minimum edit cost

[SparseDefs](../lean/InversionMoments/SparseDefs.lean) defines `joins` by allowing any pair of endpoint readings and `orbitBest` by minimization over histories joining them. `crowded` records indices with another start at circular distance strictly less than \(L\). Repeated starts are counted at each index. [SparseSigns](../lean/InversionMoments/SparseSigns.lean) shows that the marker beginning at an isolated start changes sign. [SparseReadings](../lean/InversionMoments/SparseReadings.lean) assigns a distinct first touch to each such marker in any candidate history with matching relative orientation. With opposite orientations the complement of the changed-sign set forces at least \(m\) edits when \(2Lm\le n\).

[SparseEdits](../lean/InversionMoments/SparseEdits.lean) uses a positive length distribution \(\pi\) summing to one and any \(C\ge0\) bounding every \(-\log\pi_\ell\). Its probability-based costs are \(\log n-\log\pi_\ell\). [SparsePairs](../lean/InversionMoments/SparsePairs.lean) averages over all functions from event indices to starts by translating a single coordinate. [SparseCount](../lean/InversionMoments/SparseCount.lean) bounds the conditional absolute error with an extra term \(2Lm^2/n\) covering histories of arbitrary length.

In [SparseRiskDefs](../lean/InversionMoments/SparseRiskDefs.lean) the quantity `errorByCount` averages \(|D_\pi/\log n-\mu|\) at a fixed count. The weights `w` give a normalized conditional distribution over length vectors for each vector of starts. The input `d` must be an actual attained orbit minimum for each marked history, with a bijective starting order that can depend on the history. The bound is uniform in that choice. Any further randomness of the starting order can be averaged conditionally because the pointwise estimate `orbit_gap` holds for every such order.

[SparseRisk](../lean/InversionMoments/SparseRisk.lean) proves summability and an upper bound on the Poisson average. In [SparseLimit](../lean/InversionMoments/SparseLimit.lean), `q` is the positive path length \(\sigma\) and \(s_n\to0\) with \(ns_n\to\infty\). Dividing the mean absolute error by \(ns_n\) gives the error for the rescaled cost about \(\sigma\) when \(\mu=ns_n\sigma\). Its limit is zero. The tree argument in Section 6 explains the Poisson path law and the simultaneous implication for topology. The model uses a common positive length distribution to interpret the fixed weights as true negative log probabilities. The deterministic bounds and risk inequality tolerate other conditional length laws.

## Checks

The [finite checker](../checks/verify.py) enumerates short event sequences and propagates distributions on signed permutations using an explicit Poisson mixture truncated after count 12. For its test rates it checks that the missing mass is below the stated numerical tolerance. It compares the product of independent arm distributions with the analytic means, variance bound and recovered exposures. Other checks cover edit probabilities, tied readings, the shortest allowed circles, noisy projection, normalization of perturbed length estimates and an independently simulated quartet with different edge profiles. These are floating-point examples on synthetic orders.

At \(n=16,L=2,\pi=(0.59,0.41)\) the checker enumerates every marked history of length at most three. The most expensive such history costs less than \(4\log 16\), a lower bound for all longer histories. Simultaneous isometries let the starting reading be fixed. Relabelling markers and changing the sign convention for each marker commute with all edits and send any chosen initial order to the positive identity. Choosing the orientation in which label one is positive, then rotating it to the first position, gives a canonical reading of the final order. Thus the enumeration finds the true orbit minima for all endpoints it reaches, up to numerical precision. The checks compare these minima with the deterministic sparse bounds and test a quartet of short histories using the minimum costs directly.

The [synchronization script](../lean/scripts/sync.py) generates the signatures, [Comparator configuration](../lean/palomar/InversionMoments/comparator.json) and audit target list. The [alignment](../lean/palomar/InversionMoments/formalization.yaml) follows Comparator order. The [axiom audit](../lean/scripts/Audit.lean) imports the library modules and Solution, checks that all public targets occur and uses `collectAxioms` to reject dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Only Challenge contains statement placeholders.
