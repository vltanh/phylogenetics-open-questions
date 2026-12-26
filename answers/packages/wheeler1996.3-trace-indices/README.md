# Consistency and retention indices for inferred homology traces

This package extends the published resolution of `wheeler1996.3`. Wheeler's implied alignment constructs leaf characters by tracing residue correspondences through the selected history, and Smith and Wheeler report both indices on the implied alignment. See the [source audit](docs/sources.md) for the exact passages and assumptions.

The manuscript calculates Farris's ensemble indices for traced columns with gaps as explicit states and a finite metric cost matrix. It gives a weighted state-tree minimum, a star maximum, and a reoptimized focal score. Reoptimization reproduces the dynamic score for every exact optimum. A quartet with two equally optimal histories gives `CI, RI = 1, 1` and `2/3, 1/2`, respectively. These indices therefore describe the selected trace. The same formulas calculate ordinary indices if the traced columns coincide with a static alignment.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Exact calculation tool](scripts/trace_indices.py) and [independent checks](checks/verify.py).
- [Lean library](lean/TraceIndices/Core.lean) and [Palomar source archive](palomar-source.zip).

## Run the calculation

Use Python 3.10 or later. Save the following second quartet history as `history.json`.

```json
{
  "words": {"A": "A", "B": "C", "C": "AA", "D": "AC", "u": "A", "v": "AA"},
  "alignments": [
    ["A", "u", "A", "A"],
    ["B", "u", "C", "A"],
    ["C", "v", "AA", "AA"],
    ["D", "v", "AC", "AA"],
    ["u", "v", "-A", "AA"]
  ]
}
```

```sh
python scripts/trace_indices.py history.json
python checks/verify.py
```

Every alignment entry supplies the endpoint names and its two gapped rows. Use one entry per tree edge. The default is unit DNA-plus-gap cost. For a custom symmetric metric, pass an `alphabet` string containing `-` and a square `cost_matrix` whose rows follow that order. Rational costs and outputs use exact arithmetic. The check script uses independent ancestral-state enumeration and verifies both witness histories, additional trace decompositions, and failures of index normalization using an unminimized replay score.

## Lean and Palomar

Lean proves uniqueness of residues within components, replay decomposition, the bound of conditional cost by replay, the star maximum, the index range and the quartet's exact index values. The Steiner minimum, simultaneous column ordering, exact-history equality and global optimality of the witness histories are proved in the manuscript.

The project pins Lean `v4.37.0-rc1` and Mathlib. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The archive contains the Lean project and its Comparator configuration, the manuscript, and the exact calculator and its checks.

See [credits](docs/CREDITS.md) for attribution.
