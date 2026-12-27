# Palomar review package

**Question status: Partial.** The [verification record](docs/verification.md) gives the checked scope.

- Repository project: `answers/packages/huber2023-computing.5-quota-axioms/lean`
- Standalone project: `lean/`
- Challenge: `lean/palomar/QuotaConsensus/Challenge.lean`
- Solution: `lean/palomar/QuotaConsensus/Solution.lean`
- Comparator: `lean/palomar/QuotaConsensus/comparator.json`
- Metadata: `lean/palomar/QuotaConsensus/formalization.yaml`
- Main paper: `docs/paper.pdf`
- Reproducible archive: `submission.zip`, with `submission.zip.sha256`

The Challenge imports only Mathlib and includes the shared definitions and literal counterexample inputs. The Solution imports the proved library and matches the Challenge statements. The Challenge has intentional proof placeholders.

Run the Lean checks from `lean/`.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_targets.py --check
PATH="$(dirname "$(elan which lean)"):$PATH" lake env lake comparator --config=palomar/QuotaConsensus/comparator.json
```

The original package is pinned at [PR #269, revision `43b41539f4d68b94d84deeb34fc96a2372fb5f40`](https://github.com/vltanh/phylogenetics-open-questions/tree/43b41539f4d68b94d84deeb34fc96a2372fb5f40).

The archive builder uses fixed timestamps, includes source, manuscript, code and metadata, and writes a per-file SHA-256 manifest. It excludes caches, LaTeX temporary files, prior archives and the archive checksum itself. Rebuild with `python checks/build_submission.py` from this directory.
