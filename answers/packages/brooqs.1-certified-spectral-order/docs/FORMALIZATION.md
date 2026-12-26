# Proof map and verification

[Challenge](../lean/palomar/CycleSpectral/Challenge.lean) imports [Defs](../lean/CycleSpectral/Defs.lean), which defines the parental mixture, plane, ordering, margin, error, recovery and numerical instances. [Solution](../lean/palomar/CycleSpectral/Solution.lean) imports [CycleSpectral](../lean/CycleSpectral.lean) and proves each statement in the namespace `CycleSpectralChallenge`. The [Comparator configuration](../lean/palomar/CycleSpectral/comparator.json) specifies the exported targets.

| [Paper](paper.pdf) | Targets | Proof |
|---|---|---|
| Lemma 1 | `constant_rows`, `symmetric` | [Rows](../lean/CycleSpectral/Rows.lean) uses [RowCounts](../lean/CycleSpectral/RowCounts.lean) to sum over unordered four-sets. |
| Theorem 2 | `four_recovery`, `four_margin` | [Four](../lean/CycleSpectral/Four.lean) orders an explicit square eigenbasis and bounds its centered complement. |
| Theorem 3 | `five_recovery`, `reflected_five_recovery`, `five_margin` | [Five](../lean/CycleSpectral/Five.lean) expands the parental sums, identifies the library matrix and transports the pentagon theorem and takes the minimum absolute consecutive area. |
| Lemma 4 | `unique_order` | [Angles](../lean/CycleSpectral/Angles.lean) and [Winding](../lean/CycleSpectral/Winding.lean) treat the branch cut and changes of coordinates. [Stability](../lean/CycleSpectral/Stability.lean) proves equality up to rotation or reversal for any recovered orders. |
| Theorem 5 | `stable_order`, `stable_centered` | [Basis](../lean/CycleSpectral/Basis.lean), [Extrema](../lean/CycleSpectral/Extrema.lean), [Projection](../lean/CycleSpectral/Projection.lean) and [Deformation](../lean/CycleSpectral/Deformation.lean) give spectral and determinant estimates. The second target drops the symmetry and row-sum requirement on the source. |
| Theorem 6 | `sample_order_bound` | [SampleTail](../lean/CycleSpectral/SampleTail.lean) uses the bounded subgaussian moment generating function. [SampleCore](../lean/CycleSpectral/SampleCore.lean) passes from entrywise errors to operator norm. [Sample](../lean/CycleSpectral/Sample.lean) applies stability. |
| Theorem 7 | `boundary_nineteen`, `boundary_twenty`, `nineteen_margin`, `twenty_margin` | [Boundary](../lean/CycleSpectral/Boundary.lean) uses the exact certificates below. |
| Corollary 8 | `failure_neighborhood`, `twenty_success_bound` | [Boundary](../lean/CycleSpectral/Boundary.lean) excludes true recovery in a centered operator ball and bounds its probability under sampling. |
| Theorem 9 | `eventual_order`, `small_consistency`, `twenty_persistent_failure` | [Strong](../lean/CycleSpectral/Strong.lean) sums the exponential bounds over prefixes and applies the first Borel–Cantelli lemma. The small cycles use the area margins in Theorems 2 and 3. The twenty-cycle uses the margin from Theorem 7 and the uniqueness lemma. |
| Lemma 10 | `binary_replay_population` | [Five](../lean/CycleSpectral/Five.lean) applies the positive pentagon theorem to the exact parameters. |

## Mathematical scope

A positive parameter has inheritance in $(0,1)$ and path survivals in $(0,1)$. The model starts at the one-lineage parental mixture, summing over increasing positions with shifts zero and one. The manuscript explains the reduction from the network, the interpretation of the empirical component matrices, the simple polygon construction, and when an ordinary full Laplacian sort agrees with the centered sort. Lean proves the finite matrix estimates and almost-sure eventual recovery along the prefix means of an independent sequence of matrices. The supplied observations may be dependent across entries and must be independent across observations. The hybrid step and the choice of a component partition are external.

The proof of Theorem 3 uses the [pinned dependency](https://github.com/formal-phylogenetics/lean4-brooqs/tree/a9cb1551c9273a9268e8b7c92476d7f949decc93). The identity `five_eq` checks the match to `Brooqs.fiveF` for arbitrary input values. Positivity discharges `Brooqs.FiveParams`. The proof uses `spectrallyConvex_fiveF`, `fiveF_gap`, and `pentGood_spectral` for a separated spectral pair and an increasing order of polar angles. The signed area test for the cumulative polygon is specific to the pentagon proof.

## Exact certificates

[Entries](../lean/CycleSpectral/Entries.lean) rewrites increasing quadruples in terms of the two positions occupied by a fixed pair. It proves the scaling of each integer matrix entry by $15000(10^6)^{d-2}$. [Integral](../lean/CycleSpectral/Integral.lean) uses pairs of natural numbers for signed quantities, proves the interpretation of the scaled Gram matrix and applies `Brooqs.eigenvalue_lt_of_diagDom` and `Brooqs.lt_eigenvalue_of_diagDom`. [Residual](../lean/CycleSpectral/Residual.lean) applies `Brooqs.dist_sq_mul_le_residual` and controls the normalization of the projected vector. The raw trial vectors have scale $10^{20}$.

[Certificate](../lean/CycleSpectral/Certificate.lean) defines the conjunction of integer tests and derives the centered separation and signed coordinate bounds. [Trial19](../lean/CycleSpectral/Trial19.lean) and [Trial20](../lean/CycleSpectral/Trial20.lean) supply integer data and reduce the tests by `decide +kernel`. [TrialAngles](../lean/CycleSpectral/TrialAngles.lean) verifies the half-plane signs, the strict angular sort, the margin and the determinant intervals. The order in the twenty-cycle begins $0,1,\ldots,16,19,17,18$ and differs from the library's separate counterexample.

[verify.py](../checks/verify.py) uses the standard library. It checks the stated parameters and claims, computes the rational F-matrix from unordered quartets, isolates eigenvalues using rational inertia with independent trial axes, and verifies the binary replay's exact order. Its check of the Lean tables uses direct rational matrix products. It tests the pentagon identity on a rational grid and the reflection block on its symmetric subfamily.

## Reproduction

Run from the package root, with the Lean version in [lean-toolchain](../lean/lean-toolchain).

```sh
python3 -B checks/verify.py
python3 -B checks/sync_palomar.py --check
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B ../checks/comparator.py "$PWD"
```

[Audit](../lean/scripts/Audit.lean) imports all project proof modules, including private declarations, and checks every Solution target. It uses `collectAxioms` with the standard axioms `propext`, `Quot.sound` and `Classical.choice`. Only Challenge contains benchmark placeholders. The audit writes the proof dependencies to `.lake/route_deps.tsv` for comparison with the [paper routes](paper_routes.tsv). The pinned dependency versions are in [lake-manifest.json](../lean/lake-manifest.json).

Optional numerical commands use [requirements.txt](../checks/requirements.txt) and run from the package root. The generator writes JSON to standard output. Its output is untrusted until verified. Eigenvector signs can differ between eigensolver builds.

```sh
python3 -B checks/generate_certificates.py
python3 -B checks/generate_certificates.py --trial 19
python3 -B checks/generate_certificates.py --trial 20
python3 -B checks/replay_native.py /path/to/circular_seriation.py
```

The numerical routine and pinned source are described in [Source audit](../SOURCE_AUDIT.md). The pinned replay is an implementation experiment. Lean and the exact rational verifier reason about the population matrix.
