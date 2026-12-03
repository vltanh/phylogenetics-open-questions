# Fusing local and global libraries for normalized COFFEE SegmentDP

This draft answers the constructive part of `hga-coffee.1`. It fuses
normalized global and local residue-pair evidence and replaces SegmentDP's
unweighted support objective with exact optimization of the full COFFEE
ratio over the fixed window profiles. The revised mutation can certify a
candidate across an interval of library blends. The deterministic maximin
variant is NP-complete even for two rows. A bounded Pareto search returns
an exact answer if completed, or else certified lower and upper scores.
[Source question, p. 472](https://doi.org/10.1007/11527503_56)

## Run

Python 3.10+ and the standard library suffice.

```sh
python checks/optimize.py checks/ratio-example.json --blend 1/2
python checks/optimize.py checks/fusion-example.json --range 1/3 2/3
python checks/verify.py
```

The first fixture improves the exact ratio from 1/8 to 3/20 by taking a
lower raw numerator with a shorter projected length. In the second
fixture, the two source channels prefer different incorrect pairings.
The blend recovers the synthetic three-residue reference over the
specified interval.

Input is JSON. `rows` maps distinct names to aligned strings with
`-` as the gap. Set `left` to a nonempty proper subset of those
names. The other rows form the second profile. The optional
`window` is a zero-based half-open column interval. The rest of the
alignment stays fixed.

Optional `library` records specify both channels for any input row
pair. Give `rows` in their original input order and an optional fixed
nonnegative rational `weight`. In each channel, `global` or `local`,
supply alternatives with `matches` and optional `mass`.
Matches are one-based ungapped residue coordinates, strictly
increasing in each row. Each channel needs positive total mass. An
alternative can have an empty list of matches. Missing channels are
constructed by one global Needleman–Wunsch or local Smith–Waterman
trace with match (+2), mismatch (-3), and a linear gap cost of 2.
The default pair weight is one.

`--blend` is the local channel fraction. `--range` accepts two
endpoints for robust optimization. `--frontier-limit` caps the
number of non-dominated records per grid cell. Use `all` to remove
the cap or `0` to get the scalar-oracle bounds alone. The report
includes the score bracket, endpoint scores for the incumbent and
candidate, matched profile columns, and the resulting full alignment.
An endpoint-dominance flag certifies a candidate that never scores
below the incumbent over the chosen interval. The reference optimizes
a standalone segment. Incorporation into the historical HGA
executable and biological accuracy benchmarks remain open.

## Artifacts

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Library construction](checks/library.py) and [optimizer](checks/optimize.py)
- [Independent checks](checks/verify.py) and [prior work](SOURCE_AUDIT.md)
- [Lean model](lean/FusedCoffee/Defs.lean) and [draft statements](lean/FusedCoffee/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean toolchain is pinned to `leanprover/lean4:v4.37.0-rc1` and
Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All nine proofs
have explicit `sorry` placeholders. Lean and Comparator were deferred.

Li-fang Liu, Hong-wei Huo and Bao-shu Wang posed the question.
The-Anh Vu-Le directed the work. OpenAI Codex developed the
algorithm, proofs, implementation, checks and Lean draft.
