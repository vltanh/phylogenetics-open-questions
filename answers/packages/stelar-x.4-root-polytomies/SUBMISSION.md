# Standalone artifacts

`RootPolytomy-source.tar.gz` contains the independently pinned Lean and Palomar draft. The full paper, code and checks are in `submission.zip`. The SHA-256 checksum and manifest identify its contents. The release executable is referenced by its immutable archive checksum and source commit.

Run `python -B checks/build_submission.py` to rebuild both archives. The builder does not run Lean.
