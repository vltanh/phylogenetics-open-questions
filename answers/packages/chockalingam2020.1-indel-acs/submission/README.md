# Local verification archive

`palomar-submission.tar.gz` contains the paper, Lean project, metadata and checks. After extraction, use `chockalingam2020.1-indel-acs/lean` for Lean and Comparator. See `docs/SUBMISSION.md` for commands and scope.

The build compares archived bytes to the sources and records the digest in `SHA256SUMS`. Rebuild with `python3 checks/package_submission.py`.
