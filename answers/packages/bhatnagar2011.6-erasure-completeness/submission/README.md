# Standalone source archive

Check `sha256sum -c SHA256SUMS` before extracting the archive. The package includes the manuscript, exact checks, license and pinned Lean project. See the bundled README for replay and the [statement map](../lean/palomar/ErasureCompleteness/formalization.yaml) for the Lean scope.

Run `python3 checks/sync_palomar.py` to regenerate the Challenge and `python3 checks/package_submission.py` to recreate the archive from the package directory.
