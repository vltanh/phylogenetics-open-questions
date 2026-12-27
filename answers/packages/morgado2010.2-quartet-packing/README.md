# Packing local conflicts for native quartet optimization

For maximum quartet consistency a draft uses disjoint five-label conflicts to shift the native MaxSMT cost without changing optimal ties. The cuts work with integer ranks or Boolean rooted triples. On generated inputs matching the source sizes and noise rates the packed ranks finish more cases within the same time budget than direct ranks. Larger tables admit tree and conflict certificates.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Integration question](../../../questions/morgado2010.2.json) · [Size question](../../../questions/morgado2010.1.json) · [Published optimizer](../morgado2010.4-native-optimization/README.md)

## Solver and experiment

The [solver](mqc.py) reads a digit per lexicographically ordered four-subset of labels 0 through n−1. For a sorted subset a,b,c,d the digits 0, 1 and 2 pair a with b, c and d respectively. The method `rank` uses the original bounded integer encoding. The method `anchor` uses triples on the labels other than 0. Appending `-pack` adds valid conflict clauses and shifts the soft objective by a disjoint packing. A timeout carries no solution claim.

The [matched run](trial.jsonl) uses [generated inputs](sample.py) with the same sizes and perturbation levels as the artificial suite of Morgado and Marques-Silva. Plain anchored triples have the lowest overall median at each size. The [size test](large.jsonl) includes lower bounds equal to the losses of the returned trees. These measurements are specific to the recorded instances and environment.

Use Python 3.14.10 with `z3-solver==5.5.0.0` and a C++20 compiler. Run from this directory with a fresh path for the executable.

```sh
g++ -std=c++20 -Wall -Wextra -O3 check.cpp -o exact
python3 -B check.py trial.jsonl ./exact
python3 -B large.py large.jsonl
```

[Checks](check.py) compare feasible projections with exhaustive trees, enumerate the five-label inputs, reconstruct stored trees and test disjoint packed blocks by local tree enumeration. The [subset program](check.cpp) verifies matched losses independently. The printed matched columns give size, method, completions, median time censored at five seconds and completions attaining the offset. The [larger check](large.py) prints size, rate, loss, bound and seconds. A timeout under a fresh run may differ from the stored outcome.

[Benchmark](bench.py) and [larger suite](large.py) emit JSON Lines to standard output. The recorded settings use `taskset -c 7 python3 -B bench.py` and `taskset -c 12 python3 -B large.py`. Logical CPU assignments depend on the host. Each record contains the input key, method, construction time, removed cost, status and elapsed time. Completed runs include loss and a witness. A rank witness lists distances in pair order. An anchored witness selects the close pair ij, ik or jk by 0, 1 or 2 for each lexicographic triple i,j,k of nonzero labels.

## Proof map

Lean proves the rooted hierarchy representation, rank and anchored quartet tests, conflict cuts, cost shift, preservation of minimizers, packing certificate and local subset score identities. The manuscript supplies the graph interpretation, central-edge bound and dynamic program induction. Implementation and measured results are separate.

[Definitions](lean/QuartetPack/Defs.lean) specify feasible local tables, hierarchy semantics and disjoint blocks. [Trees](lean/QuartetPack/Trees.lean) reconstructs the hierarchy. [Ranks](lean/QuartetPack/Ranks.lean) interprets the original indicator. [Packing](lean/QuartetPack/Packing.lean) proves the cuts and cost changes. [Scoring](lean/QuartetPack/Scoring.lean) covers the join and incidence correction in the independent recursion.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/QuartetPack/Solution.lean). The [Challenge](lean/palomar/QuartetPack/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `QuartetPackChallenge` | Manuscript or source |
|---|---|
| `encode` | Section 2, hierarchy and quartet tests |
| `extend` | Section 2, hierarchy and quartet tests |
| `internal` | Section 2, hierarchy and quartet tests |
| `nested` | Section 2, hierarchy and quartet tests |
| `readback` | Section 2, hierarchy and quartet tests |
| `decode` | Section 2, hierarchy and quartet tests |
| `sideTest` | Section 2, hierarchy and quartet tests |
| `quartet` | Section 2, hierarchy and quartet tests |
| `anchorNested` | Section 2, hierarchy and quartet tests |
| `anchorRead` | Section 2, hierarchy and quartet tests |
| `leafRead` | Section 2, hierarchy and quartet tests |
| `farther` | Section 2, rank interpretation |
| `rankTable` | Section 2, rank interpretation |
| `rankTest` | Sections 1 and 2, indicator (1) |
| `countRank` | Section 2, rank interpretation |
| `exclude` | Section 3, cuts and objective |
| `saturate` | Section 3, cuts and objective |
| `conflict` | Section 3, cuts and objective |
| `unitShift` | Section 3, cuts and objective |
| `packed` | Section 3, cuts and objective |
| `optimum` | Section 3, cuts and objective |
| `certificate` | Section 3, cuts and objective |
| `native` | Section 1, native objective |
| `incident` | Section 4, correction for a filled split |
| `extendSeen` | Section 4, independent subset scores |
| `joinSeen` | Section 4, independent subset scores |
| `earlier` | Section 4, independent subset scores |
| `sumBit` | Section 4, independent subset scores |
| `scoring` | Section 4, independent subset scores |
