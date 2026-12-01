# Coordinating and independent review

Reviewed 2026-11-29 against Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The coordinating agent inspected
the manuscript and proof sources; two separate research agents reviewed the
core rate-mixture argument and the concentration/neighbor-joining modules.
This is a source-reviewed proof draft, not a kernel-checked theorem package.

## Established result

Independent finite rate draws for each population at each locus preserve
METAL's expected additive metric on a nonclock species tree. The population
laws are fixed across independent loci. A shared draw within a population
allows the two ancestral lineages to experience the same local rate; it is
not incorrectly treated as two independent rate draws.

The proof separates descendant paths from the common ancestral factor,
expresses each internal-edge gain as a nonnegative variance plus coalescent
gain, and characterizes every collapsed positive-duration internal edge.
The explicit rate/coalescence envelopes give both an effective internal-edge
margin and a correlation lower bound. Weighted concentration uses independent
loci, allowing arbitrary dependence among their sites. The fixed-GTR
structural extension applies the same scalar argument mode by mode.

## Independent review and strengthened proof chain

The PoMo research agent found no mathematical blocker in the factorization,
gain identity, zero-edge equivalence, uniform bounds or concentration constant.
The manuscript explicitly retains finite support, independence between
populations, identical population-specific laws across loci, and the common
fixed substitution matrix in the GTR extension.

The coordinator supplied `Concentration.lean`: the weighted tail bound is
derived from Mathlib's bounded-variable sub-Gaussian theorem, independent-sum
closure and Chernoff bound. It is not assumed as an unexplained hypothesis.
The effective-locus normalization, two-sided tail, finite union, and literal
JC transformation yielding the coefficient `9/8` are included. A separate
agent checked the named APIs against the pinned Mathlib source.

The coordinator also supplied `NeighborJoining.lean`. It proves the literal
finite row-sum shift, common Q-criterion shift, reduction formula and unchanged
distance errors. Two agents confirmed that these support induction through
neighbor joining: pendant shifts can lengthen all pendant edges before the
classical all-edge safety-radius theorem is applied. Preservation of quartet
splits is an additional conclusion, not a substitute for that argument.

## Executed validation

The independent exact checker uses integer rates and durations in multiples
of `log(2)`, so full environment sums and coalescent factors are rational.
It passed **1,056 local cases**, **1,584 equality-boundary assertions**,
**1,183 pair laws from 57,488 explicit rate-environment assignments**,
**625 quartet comparisons**, and **1,538 envelope comparisons** on
**122 rooted trees**.

Source synchronization compares the independent Challenge and Solution with
the proof library; source scans find no library admissions or custom axioms.
Metadata is checked against the official v0.4 schema, the PDF is visually
reviewed, and `checks/package_submission.py --check` validates the deterministic
archive and every payload hash. The JSON program is a practical reference
implementation, not extracted verified code.

## Explicit boundaries

The continuous MSC-to-two-lineage interpretation, evaluation of the waiting
time integral, classical JC69/GTR spectral identities, graph-path interpretation
and Atteson reconstruction theorem are external background. The new finite
expectations, inequalities, concentration and NJ-shift algebra have matching
source proofs. The GTR corollary is structural; the quantitative data theorem
is for JC69.

The result does not cover arbitrary dependence among population rates,
continuous rate laws, within-edge random rate profiles, changes of Q or its
stationary vector, missingness/selection driven by the genealogy, or recovery
of the root and original population parameters. Shared global-rate nonclock
counterexamples are credited rather than contradicted.

Lean compilation, kernel verification, runtime axiom inventory, Comparator
and NanoDa have not run. The independent Challenge has intentional holes;
the Solution and proof library do not. No Palomar submission or human
specialist review has occurred. Novelty and publication priority remain
subject to further expert review.
