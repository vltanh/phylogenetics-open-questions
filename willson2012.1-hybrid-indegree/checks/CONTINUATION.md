# Unknown-inheritance continuation status

The accepted five-target baseline remains verified at source commit `0ab87c4033f4aa7d477e52c4dced5317f3f02c90`; see [VERIFICATION.md](VERIFICATION.md).

The continuation adds candidate Lean proofs of an observable-rank reconstruction theorem and a structural sufficient condition using exclusive private forks. **These new modules and the three additional Palomar targets have not yet been compiled or accepted by the comparator.** Source is supplied without proof placeholders, but that does not establish kernel acceptance.

Before the managed executor became unavailable on 29 November 2026, the exact Python continuation checks completed successfully:

```text
Unknown-inheritance exact verification passed: indegrees 2–30 with all forks and with one omitted fork; three interacting hybrids; deficient-rank star correctly reported.
```

These checks compare the dynamic covariance with direct enumeration over independent parent choices, recover the original rational probabilities and all edge weights, and confirm that the known positive star fiber is reported as lacking this rank certificate. They are implementation checks, not substitutes for Lean verification.

The new source was reconstructed from the successful write operations and saved as immutable GitHub blobs for the next PR update. No accepted baseline proof module (Defs, Basic, Recovery, Model, Displayed, or Star) was changed. Remote CI must compile the new modules, synchronize both independent definition blocks, audit all declarations, run the exact checks, and accept all eight targets in a fresh-copy comparator with Nanoda before the extension is called verified. No Palomar submission has been made.
