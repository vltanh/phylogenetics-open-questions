# Infinite prefixes under insertion bias

**Catalogue question:** `ganesh2019.3` — **Partial**.
**Scoped lower-bound results:** **Claimed**.
**Lean:** source-reviewed draft; uncompiled and not kernel-verified.

## Result

Infinitely long inputs do not by themselves permit phylogenetic reconstruction from short prefixes under large insertion–deletion asymmetry.

For every fixed `0 ≤ γ < 1`, this package constructs a fixed, known, homogeneous CFN–Indel channel, strictly below the source paper's Kesten–Stigum threshold, on which first prefixes of length `O(n^γ)` leave a positive worst-case reconstruction error. The trees are balanced, have logarithmic depth and discretized edge lengths, substitutions have positive probability, and deletion probability is zero. The channel is fixed as `n` grows; its threshold gap and error constant depend on `γ`.

The mechanism is expansion of the first ancestral site's descendant family. This family can fill every observed prefix. Two different top-level quartet arrangements then share an observation component of fixed positive probability.

For insertion probability `p`, substitution probability `s`, moment order `r ≥ 1`, and `n = 4·2^h` leaves, define

```
a = 1 − p + p·2^(−r)
c = [(1 − p)(1 − s)]^6.
```

Every randomized test of the two constructed topologies has maximum error at least

```
c/2 · [1 − 4 k^r (2a)^h].
```

A concrete channel, `p = 3/4`, `s = 1/64`, has a necessary prefix exponent of
`log₂(32/19)/4 ≈ 0.18801812` for a fixed positive accuracy target. Taking `p = 1−2^(−r)` and `s = 2^(−r)/16` makes the lower-bound exponent approach one.

## Scope

This does not contradict Ganesh–Zhang's finite-sequence theorem: the construction violates its small-asymmetry hypothesis. It does not establish nonidentifiability from entire infinite sequences, settle fixed-tree consistency as prefix length tends to infinity, handle positive deletion probability, or give matching upper bounds. The original catalogue question remains **Partial**.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and detailed proofs.
- `lean/InfinitePrefix/`: literal word channels, complete clades, common-subexperiment domination, infinite-prefix consistency and parameter certificates.
- `lean/palomar/InfinitePrefix/`: independent Challenge, matching Solution, Comparator configuration and submission metadata.
- `COVERAGE.md`: exact paper-to-source map and formal boundary.
- `RESEARCH.md`: source audit, repository avoidance and remaining questions.
- `checks/verify.py`, `checks/results.json`: independent exact and literal-word checks.
- `checks/package_sources.py`: regenerates 25 matching targets and 36 copied definition commands.
- `VERIFICATION.md`: what was and was not checked.

## Reproduce

From this directory:

```sh
python checks/verify.py --output checks/results.json
python checks/package_sources.py
```

The proof project uses Lean `v4.37.0-rc1` and the reference layout's exact Mathlib revision. Lean compilation, the kernel axiom audit, Comparator and NanoDa were not run. No external Palomar submission or acceptance is claimed.

## Prepared submission

The complete manuscript is available as [`docs/paper.pdf`](docs/paper.pdf).
[`PALOMAR.md`](PALOMAR.md) names the project path, independent Challenge, supplied
Solution, Comparator configuration, metadata and remaining formal validation commands.
[`submission.zip`](submission.zip) contains the complete prepared package;
[`MANIFEST.json`](MANIFEST.json) and [`submission.sha256`](submission.sha256) record
its contents and checksum. No external submission was made.

The coordinating review validated metadata against the included official v0.4 schema,
checked exact target-header parity and archive contents, and visually reviewed every
page of the rendered paper. This does not change the uncompiled status of the Lean draft.
