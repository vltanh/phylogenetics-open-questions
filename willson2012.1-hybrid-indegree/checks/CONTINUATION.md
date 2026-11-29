# Unknown-inheritance continuation results

The complete continuation is independently verified at source commit [`935c6533f6fa29772f88b2e86e536949c2cde0db`](https://github.com/vltanh/phylogenetics-open-questions/commit/935c6533f6fa29772f88b2e86e536949c2cde0db). [CI job 141398249448](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279509017/job/141398249448) accepted all eight theorem statements and proofs after a clean-copy rebuild with the normal sandbox. Nanoda accepted at 16:12:14 UTC and Lean's default kernel at 16:12:19 UTC on 29 November 2026. See [VERIFICATION.md](VERIFICATION.md) for the complete record and reproduction commands.

The continuation proves an observable-rank reconstruction theorem and a structural sufficient condition using exclusive private forks. All new modules, both Solutions, and both independent Challenges compile with the pinned toolchain. The complete audit checks **343 declarations**: 335 library declarations and eight Palomar targets. Only `propext`, `Classical.choice`, and `Quot.sound` occur; see [lean-axioms.txt](lean-axioms.txt). Both shared-definition synchronization checks pass.

The same successful CI job ran the independent exact implementation checks:

```text
Unknown-inheritance exact verification passed: indegrees 2–30 with all forks and with one omitted fork; three interacting hybrids; deficient-rank star correctly reported.
```

These checks compare the dynamic covariance with direct enumeration over independent parent choices, recover the original rational probabilities and all edge weights, and confirm that the known positive star fiber is reported as lacking this rank certificate. They are implementation checks, not substitutes for Lean verification.

The three-hybrid example was also run through the actual command-line program, which returned exact model fit with residual zero. Its three selected square matrices have determinants `28/121`, `-252/1331`, and `-4/165`. An independent agent reviewed the structural theorem, graph-derived externality, covariance deletion argument, and scope and found no mathematical mismatch. The final nine-page paper renders without warnings and has been visually reviewed.

The structural theorem requires a positive private fork on every parent branch. It is a sufficient class, not a characterization of all identifiable networks; the broader observed-rank theorem can also use normalization and fewer external observations. Failure of this rank certificate does not prove nonidentifiability by other methods. General unknown-inheritance recovery outside the stated conditions remains open in this package.

The original five-target package remains accepted at `0ab87c4033f4aa7d477e52c4dced5317f3f02c90`. Its proof modules Defs, Basic, Recovery, Model, Displayed, and Star were preserved in the continuation. The reconstructed source checkpoint, final compilation repairs, and accepted proof snapshot are retained in the repository history. No Palomar submission has been made.
