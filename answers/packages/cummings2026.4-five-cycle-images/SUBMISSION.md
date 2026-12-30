# Verification materials

The [complete archive](submission.zip) includes the [paper](docs/paper.pdf), the [proof correspondence](docs/FORMALIZATION.md), exact tests, source maps under their [upstream license](upstream/LICENSE) and the Lean project. The [standalone Lean archive](FiveCycleImages-source.tar.gz) contains the Lake project and its [Comparator configuration](lean/palomar/FiveCycleImages/comparator.json).

The [file manifest](MANIFEST.json) records payload hashes. Check the [archive checksum](submission.zip.sha256) with `sha256sum -c submission.zip.sha256`. The [build script](checks/build_submission.py) constructs and checks both archives. See the [verification commands](README.md#verification) to replay source tests.

Local Comparator replay passed under the Lean kernel, NanoDa and verified Con-Ron. The [metadata](lean/palomar/FiveCycleImages/formalization.yaml) records theorem targets and the mathematical scope of the proofs. The package contributions are licensed under Apache-2.0, with cited material under its own terms.
