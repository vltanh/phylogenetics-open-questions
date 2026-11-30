# Palomar review package

**Question status: Partial.** The two-quota subclass is completely characterized. Sources are complete, source-reviewed **uncompiled drafts**.

- Project directory: `lean/`
- Challenge: `lean/palomar/QuotaConsensus/Challenge.lean`
- Solution: `lean/palomar/QuotaConsensus/Solution.lean`
- Comparator: `lean/palomar/QuotaConsensus/comparator.json`
- Metadata: `lean/palomar/QuotaConsensus/formalization.yaml`
- Main paper: `docs/paper.pdf`
- Reproducible archive: `submission.zip`, with `submission.zip.sha256`

There are seven matching targets. The Challenge imports only Mathlib and includes independent copies of the real definitions and literal counterexample inputs. It does not import the proof library. The Solution imports the proof library and proves the identical targets. Only the Challenge has intentional holes.

Suggested receiving-stage procedure: inspect the paper and theorem map; run `lake build` from `lean/`; execute the included axiom audit and the configured Comparator/NanoDa checks. Those formal verification stages were not executed for this handoff. No submission, acceptance, author endorsement, or human review is represented as completed.

The archive builder uses fixed timestamps, includes source, manuscript, code and metadata, and writes a per-file SHA-256 manifest. It excludes caches, LaTeX temporary files, prior archives and the archive checksum itself. Rebuild with `python checks/build_submission.py` from this directory.
