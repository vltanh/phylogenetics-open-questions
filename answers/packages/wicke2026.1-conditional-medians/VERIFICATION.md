# Verification

The Python checks enumerate admissible completions and validate rooted binary expansions. They compare the edge traversal with direct leaf scans and compute exact losses for the symmetric, Jaccard and reinforcement witnesses. The implementation reads nonnegative profile weights through an iterable.

```sh
python -B checks/verify.py
python -B checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The Lean statements model finite sets and rational scores. Scaffold realization, compatibility, the network witnesses and traversal complexity appear in the manuscript. The upstream Julia implementation is referenced by its pinned source revision. The executable checks run the Python reference.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/ConditionalMedians/comparator.json
```
