# Paper-to-Lean coverage

All entries below refer to complete **source proof drafts**. Compilation and
kernel verification have not been run. A target is an interface selected for
Palomar; counting targets does not count independent research results.

## Literal model and integrated recovery

`Kernel.lean` represents the ordered pair of uncoalesced lineages as a function
`E → E → ℝ`. Its `survive` operation is diagonal exponential killing;
`splitKernel` and `mergeKernel` implement the actual hybrid and tree routing
rules. The finite pushforward sums over the incoming ordered states.
Nonnegativity, support, transition-row normalization, positive active diagonals
and the exact hybrid diagonals are proved from these formulas. The `mask`
operation does not discard probability: the raw pushforward already has the
required support, and `split_mask_is_identity` and `merge_mask_is_identity`
prove equality with the unmasked operation.

`Evolved` is an inductive finite event history used for reachable-state
invariants. Its freshness condition is relative to the current active set;
the invariant itself therefore applies to a broader collection of sequences
than globally fresh graph-edge histories. It is not used alone as a definition
of an input DAG.

`History.Persists` records the literal flows and events that do not touch a
fixed live population edge. Induction proves its entire lifetime diagonal
formula. `edgeFromBirth` computes the spectral record from the edge's actual
birth state, rate and endpoints. The integrated theorem
`model_derived_profiles_identifiable` takes:

- actual reachable birth-state proofs;
- positive rates, positive lifetimes and rate separation;
- chronological `Persists` certificates for every live edge at each event-free
  time and zeros on inactive edges;
- equality of the two actual pair-state hazard sums.

It **derives** the spectral identity and unique matching of all edge records
in both directions. It does not take a spectral density formula as an input
assumption. Each edge has one interval; persistence forbids removing and then
restarting the tracked label within that interval.

For a dated graph, sorting its vertices and assigning one globally fresh label
to each edge supplies those certificates: between its endpoints an edge is
untouched; after its endpoint it is inactive. This chronological graph-to-trace
construction is given in the manuscript. The package does not implement an
external graph-format parser or a second general-purpose directed-graph
library. Edge incidence is represented by equality of endpoint ages; the
assumption that distinct internal vertices have distinct ages is what makes
this representation faithful. The initial leaf retains its known label.

## Selected interfaces

Namespaces below are under `SpectralRecovery` unless stated otherwise.

| Paper statement | Declaration | Exact content |
|---|---|---|
| Lemma 1 | `Kernel.evolved_invariants` | Every finite reachable state is nonnegative, supported on its active edges, and positive on each active diagonal. |
| Equation (3) | `Kernel.split_kernel_total` | Each literal hybrid routing row sums to one. |
| Equation (3) | `Kernel.merge_kernel_total` | Each literal tree routing row sums to one. |
| Equation (3) | `Kernel.split_mask_is_identity` | Hybrid pushforward needs no support truncation. |
| Equation (3) | `Kernel.merge_mask_is_identity` | Tree pushforward needs no support truncation. |
| Theorem 4 | `Kernel.evolved_hybrid_diagonals` | Fresh parent diagonals equal the incoming child diagonal times the specified pair-choice probabilities. |
| Lemma 1 | `History.persistent_diagonal` | Arbitrary finite untouched histories give the exact lifetime exponential decay. |
| Lemma 1 | `History.records_from_reachable_births_valid` | Literal reachable birth states yield positive rates/amplitudes and valid lifetimes. |
| Lemma 1 | `History.density_from_actual_histories` | The actual pair-state hazard sum equals the derived truncated exponential profile. |
| Theorem 4 | `History.model_derived_profiles_identifiable` | Equal model-derived hazards imply unique complete edge-record matchings, with unknown finite edge universes. |
| Lemma 2 | `finite_power_coefficients_unique` | Finite Vandermonde moment uniqueness. |
| Lemma 2 | `finite_exp_coefficients_unique_fintype` | Distinct real exponentials are independent on any nonempty open interval. |
| Theorem 3 | `separated_profiles_identifiable` | Equal positive profiles, away from their combined finite endpoints, recover all rates, amplitudes and lifetimes. |
| Theorem 4 | `recovered_incidence` | Matching lifetime records preserve equality of older and younger endpoints. |
| Equation (5) | `Hybrid.boundary_mass_from_amplitude` | The recovered rate and amplitude give the appropriate boundary diagonal mass. |
| Equation (6) | `Hybrid.diagonal_ratio_inverse` | Dividing fresh-parent diagonals by the positive child diagonal recovers both inheritance parameters. |
| Theorem 4 | `Hybrid.pair_inheritance_injective` | The two diagonal transition factors identify the parameters jointly. |
| Corollary 5 | `leafwise_geometry_assembly` | Unique global edge matching and preservation of all leaf memberships follow from local matching, rate separation and leaf coverage. |
| Corollary 6 | `at_most_three_rate_jump_detected` | A nonzero combination of at most three distinct rates has a nonzero zeroth, first or second power moment. |
| Lemma 7 | `Sequence.jc_pair_match_marginal` | Summing the literal sixteen stationary JC pair probabilities gives the match/mismatch kernel. |
| Lemma 7 | `Sequence.linked_score_moment` | Summing the actual conditionally independent binary block law times its product score gives the kth power of the shared contrast. |
| Equation (7) | `Sequence.conditional_laplace_sample` | The known-clock contrast gives exp(−νkt) exactly. |
| Section 5 | `Sequence.pattern_score_bound` | Every linked product score has absolute value at most one. |
| Lemma 8 | `Sequence.factors_zero_of_prefix` | A literal product of forward filters and a zero prefix force the entire sequence to vanish. |
| Lemma 8 | `Sequence.bounded_endpoint_zero` | At most 2M affine-geometric terms of degree below M, with M≤2B, are determined by their first 8B² values. The annihilator is derived. |
| Lemma 8 | `Sequence.clearing_identity` | The actual endpoint fractions multiplied by the positive common denominator equal the explicitly constructed cleared terms. |
| Equation (8) | `Sequence.edge_sample_integral_formula` | Normalized endpoint samples from actual `ExpEdge` records equal the elementary exponential integral formula, including infinite death. |
| Theorem 9 finite core | `Sequence.finite_profile_laplace_extension` | Two actual edge families of at most B edges each have all Laplace samples equal if their first 8B² samples agree. |
| Corollary 10 finite core | `Sequence.rescaled_edge_sample` | Multiplying endpoint ages by ν and dividing the rate and amplitude by ν leaves normalized actual endpoint samples unchanged. |

All 29 headers are copied verbatim from the implementation into Challenge and
Solution. Challenge imports only Mathlib and contains independently copied
model definitions, with no implementation theorem proofs. Solution imports
the library and supplies the exact proof terms through the selected theorems.
The synchronization script checks the complete generated sources and audit
configuration, not only the number of declarations.

## Graph and analytic interpretation

Theorem 4 composes the finite-history, spectral, incidence and inverse
statements. The recovered endpoints determine graph vertices because internal
ages are distinct. The retained unary boundaries are part of this population
graph; their exterior taxon labels and biological interpretation are not
inferred by the single-pair theorem.

In Corollary 5, `EdgeGeometry` retains rate and endpoints and deliberately
discards amplitude: the latter depends on which leaf was sampled. The gluing
theorem preserves each known leaf's ancestry membership. Internal vertices
glue by age, and distinct leaves at age zero retain their known profile
labels. The mathematical fact that each edge of a finite phylogenetic network
has a leaf descendant supplies the coverage hypothesis.

Corollary 6 applies the finite moment theorem to the difference of the two
analytic continuations at one binary vertex. Its coefficients are the signed
positive edge amplitudes evaluated at that age; untouched terms cancel. The
formal target proves the nonvanishing finite algebraic statement. The
identification of those three moments with one-sided derivatives is ordinary
differentiation of a finite exponential sum, explained in the paper rather
than packaged as a second global smoothness formalization.

## Standard background and explicit limits

### Sequence observation and finite determination

`SequenceObservation.lean` starts from the actual sixteen stationary-root JC
pair probabilities, aggregates match indicators, enumerates all binary linked
patterns, and computes their product-score expectation. Its definition uses a
single shared contrast for all sites; it does not average a fresh genealogy
independently at each site. `conditional_laplace_sample` then substitutes the
exponential clock contrast. Integration of this finite conditional identity
against the genealogy law is ordinary finite linearity of expectation and is
explained in the manuscript, not represented by a new continuous probability
space in Lean.

`SequenceLaplace.lean` constructs normalized endpoint fractions from actual
`ExpEdge` records, and proves their equality to the displayed elementary
integral formula. The continuous improper integral itself is standard
background. Each endpoint's remaining denominator factors are constructed
explicitly. The source proves the clearing identity, positive denominator,
exact endpoint count and factor-count bound. It compares unknown edge families
with repeated rates across alternatives and includes a zero upper-endpoint
coefficient for the infinite root stem.

`SequenceRecurrence.lean` proves the affine-times-geometric annihilation rule,
commutation of forward filters, annihilation of their finite sum and monic
prefix uniqueness. Thus the final finite-to-all-sample theorem does not assume
an annihilating recurrence or the desired future equality.

Theorem 9 combines these exact finite statements with classical Hausdorff
uniqueness on [0,1] and the already established network theorem. The paper gives
the polynomial-approximation proof of the measure interface and cites its
classical source. It is **not** a complete Lean theorem about probability-law
equality. The almost-sure finiteness of T follows in the model from its positive
root-stem rate; nonnegative actual event ages place exp(−νT) in (0,1]. The
network assumptions, known fixed mutation rate and one genealogy per linked
block are stated in the manuscript rather than silently dropped.

For Corollary 10, `rescaledEdge` implements the change to mutation-time units.
The source proves equality of the actual endpoint samples at normalized clock
one. The continuous density change-of-variables and preservation of the finite
model under a common time rescaling are given directly in the paper. A common
unknown constant is allowed here; varying clocks are not.

The O(mL) prefix-moment calculation and union-Hoeffding bound are standard
statistical consequences of the proved score bound and conditional identity.
No separate Lean concentration theorem or finite-locus network guarantee is
claimed.

### Coalescent and spectral background

The continuous NMSC probability space, consistency of marginal sampling, the
exponential waiting-time interpretation and the known-clock conversion from
metric genealogy to coalescence time are cited model background. The package
formalizes their exact finite ordered-pair recurrence, including row sums,
support and diagonal evolution; it does not reimplement the continuous
stochastic process. Equality of exact genealogy laws gives equal continuous
epoch densities by standard differentiation. Values at the finite event set
are irrelevant and are excluded from the equality hypotheses.

The classical Prony/Hankel reconstruction stage is cited background and has
an independent exact-algebraic Python implementation; it is not claimed as
a new theorem or a separately formalized Lean algorithm. Its inputs include
a known epoch and a finite component bound. The theorem comparing arbitrary
finite networks does not require that bound.

No claim covers general equal-rate networks, simultaneous events, arbitrary
time-varying demography, unknown mutation mixtures or stable finite-locus
network estimation. Theorem 9 concerns exact laws of a specified finite linked
block in a bounded class. The IICR obstruction explains why the comparison
class cannot simply be dropped.
