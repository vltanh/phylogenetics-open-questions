# Palomar draft submission

The self-contained submission root is `lean/`.

- Challenge: `palomar/MRPRF/Challenge.lean`
- Solution: `palomar/MRPRF/Solution.lean`
- Configuration: `palomar/MRPRF/comparator.json`
- Metadata: `palomar/MRPRF/formalization.yaml`
- Canonical definitions: `MRPRF/Defs.lean`
- Proof entry point: `MRPRF/Transfer.lean`
- Pinned toolchain and dependency manifest: `lean-toolchain`, `lake-manifest.json`
- Optional post-build audit: `scripts/Audit.lean`
- Static statement alignment: `scripts/check_alignment.py`

There are 13 independent Challenge targets. The Challenge imports only canonical definitions; its 13 proof holes are intentional. The Solution imports the proof development and repeats exactly the same statement headers.

The source is a reviewed **uncompiled draft**. Compilation, kernel checking, axiom auditing, Comparator, NanoDa and remote submission have not been performed. Once kernel validation is desired, use the pinned project; the optional audit must be run after a successful build. No successful build is implied by the presence of these files.

The graph-to-counting presentation bijections and the iid law of large numbers are explicitly documented external interpretation facts. They are not silently assumed as positive-gap hypotheses, and their mechanization is not claimed.
