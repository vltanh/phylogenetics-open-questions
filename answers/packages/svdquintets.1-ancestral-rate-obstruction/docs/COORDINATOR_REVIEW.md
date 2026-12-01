# Coordinating review

Review date: 29 November 2026.

## Mathematical and model review

The coordinator independently reviewed the manuscript, charge recurrences,
determinant certificate, rank transports and source-to-paper map. The witness
uses positive parameters throughout: pair-coalescence rates one, node ages in
multiples of `log 2`, and JC decay rates one except rate two in the finite
population ancestral to `bcde`.

The finite certificate is calculated from the first-event recurrences. It
does not assume a matrix with the required rank. Restoring positive pendant
factors and applying the invertible Walsh transform transfers the computed
rank to the literal site-pattern flattening. The two exact block
determinants agree between the paper, Python certificate and Lean source.

The larger-tree argument separates rooted cherries, pairs that are not
unrooted cherries, and unrooted cherries that are not rooted. The last case
reduces to the computed five-taxon witness. Positive subdivisions preserve
the chosen marginal parameters, and MSC sampling consistency plus the
formal marginal-rank inequality gives the larger-tree implication. The
generic classification uses the explicitly stated analytic and quartet
background. It is not a claim about the ordering of SVD scores.

The original SVDquintets abstract and metadata were available. Its full
text was not. Richards' 2021 thesis was inspected directly for the
population-specific relaxed-clock model, including internal mutation-rate
parameters. The package states its own model and records this source-access
boundary. Targeted searches found no existing PR for this question; this
does not certify exhaustive literature novelty.

## Independent verification

The coordinator reran the exact verifier successfully. Independent forward
individual-charge and backward count-state calculations agree on all
1,024 Fourier entries. Inverse Walsh transformation produces 1,024 positive
site probabilities summing exactly to one. Exact elimination confirms all
ten literal and Fourier two-leaf ranks, both correct-split ranks in the
clock control, and all five correct quartet-marginal ranks.

A separately written full labeled-partition CTMC retains zero-charge
lineages rather than using the count-state reduction. Matrix-exponential
calculations agree with 256 witness and 256 clock-control character values
to at most `2.220446049250313e-16`. This numerical audit corroborates the
model reduction; it is not used as a proof oracle.

The source synchronizer passed for all **32 targets and 32 theorem
declarations**. The official Palomar v0.4 metadata schema accepted the
configuration. Toolchain, Mathlib SHA and input revision agree. Relevant
matrix-rank, determinant, Kronecker-product and analytic-identity APIs were
checked against the pinned Mathlib source.

The research agent inspected the original rendering and the coordinator
reviewed its witness and determinant page. The integration review checked
all seven pages of the revised PDF, including the new rank-ten minors for
both rooted quartet shapes. The rendering has no unresolved references
or overfull-box warnings.

The deterministic archive includes the full manuscript, proof library,
independent Challenge and Solution, metadata, reproducible checks and
review records. Its payload and archive checksums are generated after this
review. Publishing verifies that the remote tree equals the reviewed local
tree and that only this question directory changes.

## Remaining formal boundary

The integration review built the pinned Lean library and independent
Solution. All 32 configured targets passed the axiom audit and local
Comparator replay with the Lean kernel. The broader audit found no
unexpected axiom dependencies in 265 library and Solution declarations.
NanoDa replay is pending. Challenge contains the intentional proof holes.
The stochastic interpretation, general tree restriction and extension,
standard quartet results and analytic measure-zero theorem are external
background explicitly identified in the manuscript and proof map. No
Palomar submission, merge, original-author endorsement or human specialist
review is claimed.
