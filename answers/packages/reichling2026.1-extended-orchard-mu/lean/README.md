# Lean verification

The [proof map](../docs/FORMALIZATION.md) identifies the graph hypotheses and gives the correspondence with the [paper](../docs/paper.pdf). Run from this directory.

```bash
lake build
lake env lean scripts/Audit.lean
python3 -B ../checks/comparator.py .
```

For the standalone source archive use `lake comparator --config=palomar/WeightedOrchardMu/comparator.json` in place of the Python wrapper. The library and [Solution](palomar/WeightedOrchardMu/Solution.lean) are audited separately from the [Challenge](palomar/WeightedOrchardMu/Challenge.lean), which contains the statement placeholders.
