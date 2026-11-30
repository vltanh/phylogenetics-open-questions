# Coordinating review

Review date: 29 November 2026.

## Mathematical review

The coordinator and an independent research agent reviewed the actual
MSC construction, exact support mass, density comparison, JC69 agreement
calculation and finite-sample inequalities. The two candidates are fully
specified, with different unrooted quartet topologies and shifted dates.
They use the same coalescence and substitution rates. Gene observations
include the complete timed genealogy, not merely its topology.

The older genealogy support is contained in the younger support. The
three compatible merger histories have the positive exposure differences
given in the paper, so their likelihood ratios strictly favor the older
candidate. The exact one-locus support mass is

`p = exp(3*lambda*eta-6*lambda*Delta)/5`
`  + exp(lambda*eta-6*lambda*Delta)/3`
`  + 7*exp(-2*lambda*eta-6*lambda*Delta)/15`.

The resulting genealogy risk vector is `(p^m, 0)`. Constant alignments
strictly favor the younger candidate by the explicit positive JC69
agreement polynomial and the pendant-extension coupling. Integration and
products retain strictness without treating sites sharing a genealogy as
independent before conditioning.

With `lambda = T = 1`, `eta = Delta = epsilon/(16*m)` and
`nu = 3*epsilon/(46*S)`, the younger genealogy error exceeds
`1-epsilon`, the younger sequence error is at most `epsilon/2`, and
the older sequence error exceeds `1-epsilon`. The added older-tree
length is exactly `4*Delta`. All parameters and branch durations are
strictly positive for the stated hypotheses.

The result is explicitly partial: it compares two candidates with known
parameters and allows those parameters to depend on the finite sampling
design. It neither settles nuisance-profiled ML nor compares fixed-parameter
asymptotic error exponents. The standard average-risk comparison and its
symmetry consequence are credited background. Source-access limitations
and the unsuccessful PoMo alternatives are recorded separately.

## Verification performed

The coordinator reran the exact and supplementary checker successfully:
243 rational pruning cases, 540 ranked-history/timing cases, three symbolic
ODE identities, nine rational parameter certificates and three complete
256-pattern one-site MSC--JC calculations.

A separate coordinator-written calculation builds all 15 labeled
partitions and the actual population-dependent permitted merger sets.
It confirms 54 compatible-support probabilities and 162 multilocus powers
against the closed expression, with error below `9e-16`. This independent
CTMC audit does not use the reduced three-state formula as its generator.
Numerical checks corroborate rather than replace the analytic proof.

The source audit passed for all **48 independent targets** and copied
definitions. No admissions or custom axioms occur in the proof library or
Solution; only Challenge contains intentional target holes. The official
Palomar v0.4 schema, pinned toolchain, Mathlib revision, lockfile input
revision and TOML options were checked. Pinned-source inspection corrected
the probability-normalization lemma name, negative-exponent normalization,
and explicit positivity and denominator hypotheses.

The research agent visually inspected all eight PDF pages. The coordinator
additionally inspected the formal-scope discussion and statement-alignment
table. All are legible, with no clipped text or formulas. The final archive
is built after this review, checked for byte-for-byte reproducibility and
CRC integrity, and accompanied by payload and archive SHA-256 manifests.

## Remaining formal boundary

**No Lean compilation, kernel verification, runtime axiom audit, Comparator
or NanoDa execution was performed.** The proof is a source-reviewed draft.
The full graph-based construction of the MSC law and standard JC pruning
semantics remain external interpretation. The final risk-crossing theorem
has explicit sequence-risk premises, derived mathematically by the earlier
pruning, integration, mean-length and event lemmas. Global ODE uniqueness
and its nonnegative-time CTMC interpretation are distinguished in the
fidelity ledger. No external submission, merge, original-author endorsement
or human specialist review is claimed.
