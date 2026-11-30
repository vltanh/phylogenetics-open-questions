# Paper–Lean correspondence and scope

The mathematical object is a genuine finite rooted tree. `Tree` carries leaf occurrence identifiers and a reference label at every internal node. `Labeling` is the dependent type of actual internal-node labelings, and `cost` sums actual metric edge lengths. `Unique` gives pairwise disjoint child leaf sets. No desired global cost bound is included in the tree data.

## Main statement map

All canonical names below are under `SteinerTopology`; the twelve Palomar targets repeat them under `SteinerTopologyChallenge`.

| Manuscript result | Canonical declaration | Meaning |
| --- | --- | --- |
| Lemma 2.1 | `Tree.sample_rep_mem` | Every sampled representative is an actual input leaf of its subtree |
| Lemma 2.1 | `Tree.representative_injective` | Representatives of disjoint child subtrees have distinct identifiers |
| Lemma 2.1 | `Tree.sample_admissible` | Every realized labeling uses the literal source candidates |
| Lemma 2.2 | `Tree.sample_bound` | Constructed finite experiment satisfies the boundary-potential induction |
| Theorem 1.1 | `Tree.exists_candidate_bound` | An actual candidate labeling attains the weighted upper bound |
| Theorem 1.1 | `Tree.algorithm_bound` | The exact candidate objective obeys the same weighted bound |
| Theorem 1.1 | `Tree.algorithm_ratio` | A coefficient cap gives a ratio against any reference labeling |
| Corollary 3.1 | `Tree.root_degree_range_ratio` | Child counts in `[d,p]` off the root give the stated factor |
| Corollary 3.2 | `path_coefficient_envelope` | Mixed-degree paths have the finite-depth upper envelope |
| Corollary 3.2 | `pathCoefficient_replicate` | Constant-degree paths attain equality in that recurrence |
| Theorem 3.3 | `Tree.edge_candidate_bound` | Actual labels on the original two components survive root removal |
| Theorem 3.3 | `Tree.edge_algorithm_ratio` | Original-tree candidate objective has the stated ratio |

Auxiliary proofs are retained in the canonical library: finite averaging and independent products in `FiniteLaw.lean`; candidate admissibility in `Support.lean`; the local median/triangle estimate, coefficient invariance, and scalar recurrence in `Main.lean`; explicit original-edge objectives in `Edge.lean`.

## Literal source algorithm

`Candidate U p ℓ M x` means that `x` is either an input leaf label or the selected exact median of a nonempty subset of `U` with at most `p` occurrence identifiers. The median selector is a function on finite sets; it is fixed before sampling and does not adapt to the reference labeling or the sampled representative passed upwards.

`MedianSpec` states the exact finite-subset optimization property already required by the source algorithm. It is not a premise about the approximation ratio. The proof invokes this property only on the actual representative subset, whose cardinality and distinctness are proved.

Ravi and Kececioglu choose a leaf label for a one- or two-occurrence subset. `SmallMedianLeaf` records that convention. The new guarantee is stronger: it also allows arbitrary exact medians for these small subsets, while explicitly retaining all leaf labels in the candidate set. Imposing `SmallMedianLeaf` recovers the literal source set. No multiset with a reused occurrence is silently substituted for a source subset; distinct occurrences may still carry identical sequence values.

## Construction and averaging

`Law` is a finite tree of pure outcomes and nonempty uniform splits. `bind` and the dependent `pi` build the entire experiment. The caller does not supply an independence axiom, probability kernel, averaging claim, candidate witness, or desired upper bound.

At each internal tree node, the child experiments are sampled first. Their selected median is fixed before the uniformly chosen representative is passed upwards. `local_estimate` uses exact median optimality and two triangle inequalities. `sample_bound` performs the actual structural induction, and `Law.exists_mem_le` extracts a realized outcome no greater than the finite mean.

## Deliberate modeling choices

- The paper uses metrics; Lean proves the same inequalities in a pseudometric space, a harmless generalization.
- Leaf occurrence identifiers have decidable equality. Choosing the finite type of the actual input identifiers recovers the paper's finite input model. The formal median oracle is stated on finite subsets of this identifier type.
- Tree arities are `n+2`, so internal outdegree one is excluded. A graph representation with degree-two internal vertices can be suppressed before using the certificate, by the metric triangle inequality and endpoint labeling. The CLI asks users to do this explicitly.
- The reference is arbitrary and encoded in the input tree. No optimal reference is assumed. Taking an unrestricted optimum, when attained, gives the approximation ratio.
- `algorithmCost` uses the infimum of costs of admissible actual labelings. The stronger existential witness theorem is also proved. The candidate set is finite for a finite input, so the manuscript's minimum agrees with this objective; the infimum formulation does not assume an efficient optimization oracle inside the proof.
- An unrooted tree is represented by two rooted components joined by an actual edge. `edgeCost` includes that edge and `edgeAlgorithmCost` optimizes actual labels on both components. This is not merely an abstract triangle-inequality lemma.

## Explicit external boundaries

The published `2(1−1/k)` leaf-labeling bound, earlier binary-tree schemes, dynamic-programming running times, construction of optimal sequence medians, and publication-priority judgments are cited background. They are not assumed as axioms of the new weighted theorem and are not newly formalized here.

The Python program computes exact rational recurrences and searches all compatible rootings. Its refinement to the Lean definitions and its `O(|V|²)` arithmetic-operation count are ordinary mathematical/software arguments, not kernel-verified claims. The independent exact checker is finite evidence only.

The paper's insertion/removal argument shows that all rootings use the same candidate optimum. Its removal direction and the full original-edge ratio are explicit Lean theorems. The auxiliary equality between the subdivided and unsubdivided *minimum* follows on paper by insertion of an endpoint candidate label; it is not a separate Palomar target.

## Formal verification status

The draft has been reviewed as source and checked for statement/definition synchronization. No Lean compiler, elaborator, kernel, Comparator, NanoDa, or executable axiom audit has been run. The twelve Challenge placeholders are intentional; the canonical proofs and Solution contain no intentional admissions. A downstream kernel check is still required before calling this a kernel-verified formalization.
