# Verification

Run from the package directory with Python 3.10 or later, the pinned Lean toolchain and the Mathlib cache.

```sh
sha256sum --quiet -c MANIFEST.sha256
sha256sum -c palomar-source.sha256
python3 -B checks/build_archive.py --check
python3 -B checks/sync_palomar.py --check
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/joint_test.py
(cd lean && lake build)
python3 -B checks/comparator.py
```

The scaffold check enumerates cycle orderings and paths independently of the subset optimizer. It reproduces the nested loss matrix. The joint check enumerates labeled candidates by unordered set partitions through four taxa, including triangles, root galls and ordinary multifurcations. It compares the decoded rooted graph and its direct weighted path-multiset loss with the enumerated candidates for deterministic profiles, including one with repeated tree keys and a hybrid of indegree three.

The [source archive](palomar-source.zip) unpacks at its root. Inside it, start with the interface check and omit the manifest and archive checks. Comparator exports Challenge and Solution from the local build and uses Lean, Nanoda and verified Con-Ron. Only Challenge contains intentional proof placeholders. See the [proof map](docs/FORMALIZATION.md) for the hypotheses and manuscript arguments.
