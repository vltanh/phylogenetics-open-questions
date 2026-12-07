# A three-tree counterexample to level optimality of CASS

Three distinct rooted binary trees on eight taxa have a softwired cluster union of optimum level three. CASS first succeeds at budget four, both with proper ST-sets and when the full active set may be an ST-set. CASS-DC has the same gap because the input is separating and has one nontrivial incompatibility component.

[Manuscript](docs/paper.pdf) · [Review and Lean coverage](docs/REPORT.md)

Run the exhaustive candidate search and the positive traces with Python 3.

```sh
python3 -B checks/verify.py
```

The optional implementation check uses Python 3.14 and the pinned PhyloCass revision in softwired mode.

```sh
python3 -m pip install -r checks/native-requirements.txt
PYTHONHASHSEED=0 python3 -B checks/native_replay.py
```

Run the finite Lean checks from this directory.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```
