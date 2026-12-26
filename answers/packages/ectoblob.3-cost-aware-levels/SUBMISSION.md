# Local verification artifacts

* [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf)
* [Proof map](docs/FORMALIZATION.md) and [source crosswalk](docs/RESEARCH.md)
* [Standalone Lean sources](BlobLevels-source.tar.gz)
* [Complete archive](submission.zip), [SHA-256](submission.zip.sha256) and [manifest](MANIFEST.json)

The standalone project includes the [Comparator configuration](lean/palomar/BlobLevels/comparator.json) and [formalization metadata](lean/palomar/BlobLevels/formalization.yaml). Run the [library checks](lean/README.md) and [executable checks](README.md) before rebuilding the local archives with `python -B checks/build_submission.py`. The packager checks matching theorem signatures and verifies the archived payload hashes.
