# Intrinsic spectral partitions of phylogenetic placement data

**Question `evans2012.3`: Partial. Scoped results: Claimed.**

Evans and Matsen (2012, Section 6, p. 590) proposed partitioning a reference tree by the sign of the product of its first covariance eigenfunctions. This package gives a sharp criterion for when the rank-two rule is unaffected by basis rotations, a realizable failure on a four-arm tree, and a basis-invariant replacement with an exact information characterization.

## Results

- **Sharp rank-two test.** For nonzero evaluation vectors `x,y`, the product-sign coassignment is constant across all frames where both products are nonzero exactly when `dot(x,y) * det(x,y) = 0`: the rows are collinear or orthogonal. Arbitrary finite collections pass exactly when all rows lie on two perpendicular lines. A reference-row test takes linear time; a failed test returns two explicit rational frames with opposite coassignments.
- **Actual placement-data obstruction.** Four strictly positive spread-placement measures on a unit four-arm tree give a rank-three positive eigenspace with two rational orthonormal eigenbases. One produces a single cell; the other produces two cells. Every product is nonzero. Explicit arbitrarily close read datasets with simple spectra retain these conflicting partitions.
- **Intrinsic alternative.** The retained spectral kernel determines exact zero-distance classes. These are the coarsest classes preserving every retained linear statistic. Entrywise kernel error at most `δ` changes squared distances by at most `4δ`, giving a strict-margin threshold certificate.

Repeated-eigenvalue ambiguity and spectral kernels are established ideas. They are credited, not presented as new discoveries. The specific sign-product classification and source-realizable constructions are the scoped claims. No biological optimality or complete resolution of the original question is asserted.

## Deliverables

- [Six-page manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof draft](lean/SpectralPartitions/Main.lean), with 46 synchronized Challenge/Solution targets and a complete declaration-level audit script.
- [Palomar files](lean/palomar/SpectralPartitions/): independent Challenge definitions, Solution, comparator configuration, and v0.4 metadata.
- [Exact rational prototype](checks/spectral.py), [checks](checks/verify.py), [research audit](RESEARCH.md), and [verification boundary](VERIFICATION.md).
- [Submission archive](submission.zip), [file manifest](submission-manifest.json), and [SHA-256](submission.sha256).

The prototype verifies an **input rational eigensystem certificate** against the actual tree/read covariance; it is not a general exact eigensolver. It rejects a retained-rank cutoff through a repeated eigenvalue. It is independently checked Python, not code extracted from Lean.

## Verification and remaining scope

All proof sources have been manually reviewed and contain no admissions or custom axioms. Definitions and Challenge/Solution signatures agree. Exact arithmetic checks cover 2,304 rank-two pairs, 1,920 constructive failure witnesses, ten positive read datasets, covariance reconstruction, and invalid-input rejection. **Lean elaboration, compilation, kernel checking, Comparator, and NanoDa have not run.** The files are submission-ready drafts; this package has not been submitted to or accepted by Palomar.

Arbitrary rank-two rotations are admissible eigenbasis changes within a repeated-eigenvalue block; with distinct eigenvalues, they are only changes of retained-subspace coordinates. The nearby simple-spectrum example compares different datasets, not multiple eigenbases for a fixed simple-spectrum dataset. The pairwise rank-two theorem explicitly excludes nodal frames. Its collinear-or-orthogonal criterion would be wrong if zero products were silently grouped into a third cell while quantifying over every rotation. The rank-three counterexample avoids all zero products. Choosing complete eigenspaces is necessary for the invariant replacement; choosing a biologically useful rank or clustering threshold remains open.

See [REPRODUCE.md](REPRODUCE.md) for exact checks, PDF generation, archive creation, and the later Lean/Comparator verification commands. The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Credits and license

The user directed the research. OpenAI Codex performed the searches, derived the results, wrote the proof drafts and manuscript, and checked the arithmetic. Independent agents reviewed the mathematics and scope. The manuscript is a research draft and makes no claim of human review or scientific authorship approval. The audit script is adapted from the repository's Fischer reference package. Apache-2.0; see [LICENSE](LICENSE).
