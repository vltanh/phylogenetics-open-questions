# Standalone Palomar source

- Project and dependency lock are under `lean/`.
- Palomar v0.4 metadata, challenge and solution are under
  `lean/palomar/TrailIntervals/`.
- All six proof targets in the solution remain `sorry`. There are no
  intended added axioms. Lean and Comparator compilation are deferred.
- Run `python3 checks/verify.py` for the synthetic audits.
- Run `python3 checks/package.py --check` against the checked-in
  archive in the repository. This compares SHA-256 digests and file
  bytes. The standalone ZIP can be verified with the sibling
  `SHA256SUMS` file.
