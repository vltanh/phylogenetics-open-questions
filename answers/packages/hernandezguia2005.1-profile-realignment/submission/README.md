# Standalone source archive

Run `sha256sum -c SHA256SUMS` before extracting the archive. The package includes the manuscript, sampler and checks, license, pinned Lean project and [statement map](../lean/palomar/ProfileAnnealing/formalization.yaml).

Run `python3 checks/sync_palomar.py` to regenerate the Challenge and `python3 checks/package_submission.py` to recreate the archive from the package directory.
