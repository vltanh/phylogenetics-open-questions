# Prepared submission bundle

`palomar-submission.tar.gz` contains the paper, proof draft, independent Challenge/Solution, pinned Lean project, metadata and reproduction scripts.

After extraction, the Palomar project path is `bromberg2016.2-mismatch-survival/lean`. The comparator configuration and formalization metadata are under `lean/palomar/`.

Run the commands in the package README to compile the proof and execute Comparator. The current package has been reviewed as source; Lean compilation, kernel axiom audit, Comparator and NanoDa have not been run. No submission or acceptance is claimed.

This build contains 26 files. Archive contents were compared byte for byte with the source files. SHA-256 is recorded in `SHA256SUMS`. Rebuild with `python3 checks/package_submission.py`.
