# Source bundle

`CuttableRoot-source.tar.gz` contains the standalone pinned Lean project with synchronized Challenge and Solution interfaces, Comparator configuration and Palomar v0.4 metadata. The Solution has four unfinished proofs.

`submission.zip` contains the paper, source, checks and Lean project. Its SHA-256 file and manifest identify the included files. Run `python -B checks/build_submission.py` to rebuild the deterministic bundles and verify the payload. The builder does not launch Lean.
