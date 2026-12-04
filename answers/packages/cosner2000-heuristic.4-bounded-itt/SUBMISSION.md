# Standalone source submission

The archive contains the article in TeX and PDF, synthetic checks, exact scoring code, and the Lean sources. Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive revisions in the Lake manifest. `python -B checks/build_submission.py` prepares and verifies the archive.

The Challenge and Solution interfaces match statically. All three Lean proofs remain unfinished. Lean and Comparator execution were deferred.
