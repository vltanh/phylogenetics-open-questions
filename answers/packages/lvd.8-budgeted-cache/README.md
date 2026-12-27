# Optimal bounded reuse of LvD partial likelihoods

This draft addresses [lvd.8](../../../questions/lvd.8.json) for a fixed component frontier, site order and equal-size table slots. The offline archive plan minimizes total recomputation cost. An archive interval starts when its component overwrites the active table.

A synthetic two-clade family gives a linear-factor reduction in numerical work even against the best previous-column ordering. For $d$ local patterns on each side, exactly $d-1$ extra slots suffice to evaluate each frontier key only once. In a 64-tip example the archive decreased exact table evaluations from 50,688 to 5,056 with 31 extra slots.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Mathematical scope](RESEARCH_NOTE.md), [verification](VERIFICATION.md) and [credits](docs/CREDITS.md)
- [Standalone Palomar archive](palomar-source.zip) and [checksum](palomar-source.sha256)

Use Python 3.10 or later with the standard library.

```bash
python checks/verify.py
python checks/benchmark.py
```

The archive implementation takes projected requests and cache-miss costs, then replays the plan with caller-supplied component and assembly computations. The reference likelihood example uses clade vectors. Fixed-topology model-factor changes start a new numerical batch, with the old planning trace still reusable when the component keys and cost model agree. The planner's optimality is about equal-size key slots and a prescribed frontier and order.

The [Lean proof scope](VERIFICATION.md) covers interval occupancy, work identities, key reuse and local grid bounds. Native likelihood-engine performance remains open.
