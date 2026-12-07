# Fusing local and global libraries for normalized COFFEE SegmentDP

The method blends normalized global and local residue-pair evidence and
optimizes the whole-alignment COFFEE ratio over fixed window profiles.
For an interval of blends, the endpoint scores certify the worst case
and test dominance over an incumbent. The deterministic maximin decision
problem on unbounded windows is NP-complete even for a single row pair.
A capped Pareto search gives a certified score interval and a feasible
alignment. The theoretical result addresses the library construction
and window optimization in the
[HGA-COFFEE question](https://doi.org/10.1007/11527503_56).
Biological accuracy and integration with the historical HGA executable
are open.

## Run

Python 3.10 or later and the standard library suffice.

```sh
python checks/optimize.py checks/ratio-example.json --blend 1/2
python checks/optimize.py checks/fusion-example.json --range 1/3 2/3
python checks/verify.py
python checks/check_overlap.py
```

The ratio fixture improves the score from 1/8 to 3/20 by accepting a
lower numerator with a shorter projected length. In the fusion fixture,
the single channels prefer different incorrect pairings. The blend
recovers the synthetic reference over the specified interval.

Input is JSON. `rows` maps distinct names to strings of equal aligned
width, with `-` as the gap. Specify a nonempty proper subset of names
in `left`. The optional `window` is a nonempty zero-based half-open
column interval. The flanks stay fixed.

Optional `library` records specify channels for an input row pair. Give
the pair's `rows` in input order and an optional fixed nonnegative
rational `weight`. In each channel, `global` or `local`, supply
alternatives with `matches` and optional `mass`. Matches are one-based
ungapped residue coordinates that strictly increase in each row. Each
channel needs positive total mass and may include an empty alternative.
The defaults construct a global Needleman–Wunsch or local Smith–Waterman
trace with match score +2, mismatch score −3, and linear gap cost 2.
The default pair weight is one.

`--blend` specifies the local channel fraction. `--range` accepts the
endpoints for robust optimization. `--frontier-limit` caps the number
of nondominated records retained in a grid cell. Use `all` for an
uncapped search or `0` for bounds from the scalar oracles. The report
includes the score bracket, endpoint scores, profile matches and the
rendered alignment.

## Artifacts

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [primary sources](SOURCE_AUDIT.md)
- [Library construction](checks/library.py), [optimizer](checks/optimize.py),
  [exact replay](checks/verify.py) and [projection-path oracle](checks/check_overlap.py)
- [Lean model](lean/FusedCoffee/Defs.lean), [proofs](lean/FusedCoffee/Main.lean)
  and [axiom audit](lean/scripts/Audit.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz)
  and [checksum](submission/SHA256SUMS)

Lean verifies mass splitting, competing supports, merged-column and
window component identities, the parametric slack equivalence and
rational separation, endpoint certificates, and Pareto dominance under
a common completion, and the normalized Partition threshold equivalence. The [formalization scope](lean/palomar/FusedCoffee/formalization.yaml)
relates these declarations to the manuscript. Lean is pinned to
`leanprover/lean4:v4.37.0-rc1` and Mathlib to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Li-fang Liu, Hong-wei Huo and Bao-shu Wang posed the question.
