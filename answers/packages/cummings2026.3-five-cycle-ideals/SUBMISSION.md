# Verification materials

The [archive](submission.zip) contains the [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [proof map](docs/FORMALIZATION.md), Lean project, exact checks and source maps under their [upstream license](upstream/LICENSE). The [standalone Lean archive](QuintetIdeals-source.tar.gz) includes the [Comparator configuration](lean/palomar/QuintetIdeals/comparator.json), pinned toolchain and dependency lockfile.

See the [manifest](MANIFEST.json) for payload hashes. Verify the [archive digest](submission.zip.sha256) with `sha256sum -c submission.zip.sha256`. The [packaging script](checks/build_submission.py) builds the archives. The [verification commands](README.md#verification) replay the mathematical checks and declaration audit.

The [metadata](lean/palomar/QuintetIdeals/formalization.yaml) gives the target alignment and local replay results. Lean, NanoDa and verified Con-Ron accepted the Comparator replay. Package contributions are licensed under Apache-2.0.
