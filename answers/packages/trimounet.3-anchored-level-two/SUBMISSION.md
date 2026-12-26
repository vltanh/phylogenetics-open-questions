# Verification materials

The [complete archive](submission.zip) includes the [paper](docs/paper.pdf), [proof correspondence](docs/FORMALIZATION.md), graph examples, checks and Lean project. The [Lean source archive](LevelTwoMarkers-source.tar.gz) contains the standalone Lake project and [Comparator configuration](lean/palomar/LevelTwoMarkers/comparator.json).

The [manifest](MANIFEST.json) records payload hashes. The [checksum](submission.zip.sha256) covers the complete archive. The [build script](checks/build_submission.py) constructs and checks both archives. From the package directory, use `sha256sum -c submission.zip.sha256` to verify the complete archive and follow [the verification commands](README.md#verification) to run the source checks.

The proof library and Solution pass the local declaration audit. Comparator replay passed with the Lean kernel, NanoDa and verified Con-Ron. The component and observation hypotheses in the formal statements are listed in the proof correspondence. The package contributions are licensed under Apache-2.0, with cited works under their own terms.
