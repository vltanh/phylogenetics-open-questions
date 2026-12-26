# Palomar submission handoff

**Research status: Partial.** See the [verification record](STATUS.md) for the checked scope.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Project path: `answers/packages/moulton2017.3-relabelled-distance-moments/lean`
- Challenge: `palomar/NetworkMoments/Challenge.lean`
- Solution: `palomar/NetworkMoments/Solution.lean`
- Comparator: `palomar/NetworkMoments/comparator.json`
- Metadata: `palomar/NetworkMoments/formalization.yaml`
- Pinned Lean/Mathlib: `v4.37.0-rc1`, exact transitive revisions in `lake-manifest.json`.

The source package corresponds to [PR #264 at `38ea9748bb4a08b468bd1e755ba1f4c529aaede4`](https://github.com/vltanh/phylogenetics-open-questions/tree/38ea9748bb4a08b468bd1e755ba1f4c529aaede4).

The standalone archive contains the manuscript, proof sources, independent Challenge/Solution, metadata, checker and Apache license. `SOURCE_MANIFEST.sha256` records all source bytes; `SHA256SUMS` records the submission archive hash.

```sh
python3 lean/scripts/sync_targets.py --check
python3 checks/verify.py
python3 checks/package.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
PATH="$(dirname "$(elan which lean)"):$PATH" lake env lake comparator --config=palomar/NetworkMoments/comparator.json
```

The independent Challenge contains the intended proof placeholders. The Solution imports the proved library and matches the Challenge statements.
