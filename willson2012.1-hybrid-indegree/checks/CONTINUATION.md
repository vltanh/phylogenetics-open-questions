# Unknown-inheritance continuation status

The accepted five-target baseline remains verified at source commit `0ab87c4033f4aa7d477e52c4dced5317f3f02c90`; see [VERIFICATION.md](VERIFICATION.md).

The continuation adds Lean proofs of an observable-rank reconstruction theorem and a structural sufficient condition using exclusive private forks. **All new modules, both Solutions, and both independent Challenges compile locally with the pinned toolchain.** The complete axiom audit checks **343 declarations**, including all eight Palomar targets, and permits only `propext`, `Classical.choice`, and `Quot.sound`; see [lean-axioms.txt](lean-axioms.txt). Both shared-definition synchronization checks pass. Independent clean-copy Palomar comparison and Nanoda verification of the extension remain pending.

Before the managed executor became unavailable on 29 November 2026, the exact Python continuation checks completed successfully:

```text
Unknown-inheritance exact verification passed: indegrees 2–30 with all forks and with one omitted fork; three interacting hybrids; deficient-rank star correctly reported.
```

These checks compare the dynamic covariance with direct enumeration over independent parent choices, recover the original rational probabilities and all edge weights, and confirm that the known positive star fiber is reported as lacking this rank certificate. They are implementation checks, not substitutes for Lean verification.

After the executor recovered, the three-hybrid example was regenerated and the actual command-line program returned exact model fit with residual zero. Its three selected square matrices have determinants `28/121`, `-252/1331`, and `-4/165`. An independent agent reviewed the structural theorem, graph-derived externality, covariance deletion argument, and scope and found no mathematical mismatch.

The new source was reconstructed from the successful write operations, saved as immutable GitHub blobs, and subsequently compiled after the checkout was restored. No accepted baseline proof module (Defs, Basic, Recovery, Model, Displayed, or Star) was changed. Remote CI must still accept all eight targets in a fresh-copy comparator with Nanoda before the extension's independent verification is complete. No Palomar submission has been made.
