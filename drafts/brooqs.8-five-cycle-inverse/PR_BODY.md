## Question and status

`brooqs.8` asks for cycle inheritance and branch-length inference from the BROOQS F-matrix.
**Partial for the original question; Claimed complete for every positive five-component cycle.**
One directory only: `brooqs.8-five-cycle-inverse`.

## Result

Four linear contrasts give a quadratic for the middle path-edge survival, then rational formulas
recover inheritance and the two remaining nonhybrid cycle-edge survivals. The inverse is globally
unique throughout the open stochastic domain. This PR also gives a necessary-and-sufficient stochastic
image test, eleven exact negative certificates excluding every incorrect cyclic order, hybrid-component
recovery, and a global one-half Lipschitz bound for the middle and mixed outer-edge parameters.

The exact rational/quadratic-algebraic calculator reconstructs the entire F matrix. The result applies
to five-component blobs with arbitrary attached taxon blocks. It does not infer incoming hybrid-edge
lengths absent from the component-quartet law, handle arbitrary larger blobs, or fit noisy matrices.
It does not settle the BROOQS-Spectral conjecture.

## Prior work and audit

Allman–Baños–Garrote-Lopez–Rhodes2024, Propositions 22/24, already establish numerical identifiability
from **full quartet CFs**; this is explicitly credited. The contribution here is the compressed F inverse,
complete stochastic image and associated exact algorithm. The BROOQS source explicitly requests F
parameter recovery. Searches across 402 remote refs, commit messages, all-state PRs and primary
literature found no earlier original BROOQS attempt or this compressed inverse. The dated audit,
exclusions of previously attempted alternatives and a parked spectral route are documented.

## Deliverables and validation

Paper TeX/PDF; exact implementation and example; independent rational/symbolic checks; matching
Lean proof source; independent 25-target Palomar Challenge/Solution, official v0.4 metadata, comparator,
axiom-audit script, dependency pins and submission instructions.

Checks: symbolic quartet aggregation, 625 rational round trips, 7,500 order comparisons, 625 stability
comparisons, 81 radical image inversions, 12 relabelled recoveries, 11 wrong-order certificates. Independent
agent review covered the forward model, inverse and image proof, finite order exhaustion and source
fidelity. Literal target synchronization and metadata validation pass.

**Lean compilation, kernel/Comparator/NanoDa verification, human expert review and external Palomar
submission have not been performed.** This is a mathematically and source-reviewed draft, not a claim
of a compiled formal proof.

BROOQS already establishes order and hybrid-component recovery from F in its stated regime.
The finite order/zero certificates here are credited specializations supporting the numerical inverse,
not a claim of new general topological identifiability.


## November 30: new complete six-component scoped result

The same question directory now includes a [six-component paper addendum](docs/six_cycle_addendum.md), a quadratic inverse, and an exact full-matrix recognizer. A **six-contrast global injectivity theorem** holds across every positive six-cycle parameter point with known orientation. Its proof uses the strictly increasing half-chart relation `m(q)=C*q/(2q+3)^2`; shared middle edges and complementary inheritance exclude the possible second quadratic root.

Validation: independent symbolic expansion of all 15 quartet CF contributions and 3,125 independent exact rational six-cycle checks (6,250 root candidates). A separate 14-target Palomar draft plus checker and metadata has been added to the existing 25-target five-cycle package. **Both scoped cases are Claimed complete; the arbitrary-cycle question remains Partial.** No Lean compilation, kernel replay, Comparator/NanoDa or external submission.

## November 30 general-cycle extension: every positive d ≥ 5

The new [general-cycle manuscript](docs/general_cycle.md) gives a global exact inverse for **every d ≥ 7**, completing the positive known-orientation population parameter recovery alongside the existing d=5/6 cases. Its core is a universal quartet-cancellation formula for cyclic second differences, direct rational middle-edge reconstruction when d≥8 (one quadratic root at d=7), and a strictly positive inheritance coefficient extracted from F[0,1]. Exact image recognition ends with a full quartet-by-quartet forward check.

The manuscript also proves **strong consistency** of direct plug-in inversion from independent complete gene trees, allowing dependence among quartets in a given tree, and an explicit Hoeffding/union-bound concentration inequality. Exact independent checks cover 729 seven-cycle grid points, randomized positive models through d=20, and 84,080 individual quartet cancellation groups. Source-level Lean/Palomar extension adds 14 algebraic targets, for **53 total** (25+14+14). The full combinatorial aggregation and probability theorem are **not yet Lean-kernel formalized**.

**Partial catalogue status remains justified**: incoming-hybrid lengths unobservable by these CFs, the BROOQS-Spectral unknown-order conjecture, noisy/missing-data order estimation and gene-tree errors are unresolved. The prior identifiability result for uncompressed CFs is credited. No Lean compilation, axiom audit, Comparator/NanoDa, human review or external Palomar submission. All results remain research drafts.
