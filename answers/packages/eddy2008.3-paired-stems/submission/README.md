# Standalone source archive

Verify with `sha256sum -c SHA256SUMS` before extracting the archive. The package includes the manuscript, exact checks, license, pinned Lean project and [statement map](../lean/palomar/PairedStemOdds/formalization.yaml).

Run `python3 checks/sync_palomar.py` to generate the Challenge and `python3 checks/package_submission.py` to regenerate the archive from the package directory.
