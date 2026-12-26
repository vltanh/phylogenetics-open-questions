# Local verification artifacts

* [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf)
* [Proof map](docs/FORMALIZATION.md) and [source crosswalk](docs/RESEARCH.md)
* [Standalone Lean sources](RestrictedLCA-source.tar.gz)
* [Complete archive](submission.zip), [SHA-256](submission.zip.sha256) and [manifest](MANIFEST.json)

The standalone archive has its Lake project in `RestrictedLCA/lean` and its manuscript and proof map in `RestrictedLCA/docs`. The project includes the [Comparator configuration](lean/palomar/RestrictedLCA/comparator.json) and [formalization metadata](lean/palomar/RestrictedLCA/formalization.yaml). Run the [library checks](lean/README.md) and [executable checks](README.md) before rebuilding the local archives with `python -B checks/build_submission.py`. The packager checks matching theorem signatures and verifies the archived payload hashes.
