# Path-event and broadcast-channel domination of rooted trees

Two rooted trees can be ordered by every i.i.d. path event and have incomparable binary root-to-leaf experiments. Conversely, a binary leaf experiment can garble to that of another tree that is more likely to hit a path event. Both counterexamples admit equal leaf counts, leaves at depth two, and a common edge flip probability of \(1/4\). The manuscript also gives comparisons valid across ranges of common rates and the shared ordering of a tree and its independent-arm version.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact hinge and path checks](checks/verify.py) and [independent likelihood enumeration and garbling](checks/independent.py)
- [Lean claim map](docs/CLAIM_MAP.md), [standalone source archive](palomar-source.zip), and [SHA-256](palomar-source.zip.sha256)

```sh
python3 -B checks/verify.py
python3 -B checks/independent.py
python3 -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/TreeDomination/comparator.json
```
