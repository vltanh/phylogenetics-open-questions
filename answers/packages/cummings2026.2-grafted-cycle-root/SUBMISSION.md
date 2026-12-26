# Verification materials

The [complete archive](submission.zip) contains the [paper](docs/paper.pdf), its [proof map](docs/FORMALIZATION.md), the exact decoder, graph checks and Lean project. The [source archive](TransversalRooting-source.tar.gz) contains the standalone Lake project with its [Comparator configuration](lean/palomar/TransversalRooting/comparator.json).

Use `sha256sum -c submission.zip.sha256` to check the [archive checksum](submission.zip.sha256). The [manifest](MANIFEST.json) records payload hashes. The [build script](checks/build_submission.py) constructs and checks the archives. Follow the [verification commands](README.md#verification) for the mathematical tests and declaration audit.

Local Comparator replay passed with Lean, NanoDa and verified Con-Ron. The [formalization metadata](lean/palomar/TransversalRooting/formalization.yaml) links the compared statements to the manuscript. The package contributions are licensed under Apache-2.0, with cited works under their own terms.
