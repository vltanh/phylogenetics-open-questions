# Certified compressed scoring for greedy balanced minimum evolution

Draft answer to `tapo2026.2`, the question about reducing greedy BME update work in [Tapo and Zhu, Discussion lines 195–204](https://doi.org/10.64898/2026.07.27.740982).

For a supplied symmetric rank-$r$ factor with row offsets, two tree passes compute the surrogate balanced split averages. The new-taxon row is evaluated exactly. With old-dissimilarity residual range width $S$, the error in comparing two insertion edges at separation $h$ is at most $S(1-2^{-h})/2$, and the bound is sharp. The algorithm takes a compressed choice when the margin certifies it and otherwise computes the exact scores. It preserves the fixed-order greedy sequence and takes quadratic time for exact fixed-rank input. It also exposes the number of fallback steps in the trace.

The draft gives an additive comb family where discarding distant updates by any fixed cutoff changes the next exact greedy insertion. This is an exact-real obstruction. Skipping an update with a stored zero coefficient can preserve the existing IEEE recurrence on finite values.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact solver](checks/greedy.py), [example](checks/example.json), and [executable checks](checks/verify.py).
- [Lean definitions](lean/GreedyCompression/Defs.lean), [theorem targets](lean/GreedyCompression/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
python3 checks/greedy.py checks/example.json
```

The solver uses positive or signed rational input and the Python standard library. The JSON contains the symmetric `distance` matrix and optionally one `features` vector and `offsets` entry per taxon and a list of common signed `factors`. It returns a rooted display of an unrooted tree, the insertion trace and the exact width of the residual range. Feature construction is separate from the supplied-factor timing bound.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All six theorem targets have unfinished proofs. Lean and Comparator checks are deferred. The geometric comb construction and runtime analysis are in the manuscript.

Chris Tapo and Qiyun Zhu posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the source audit, proofs, implementation, exact checks and Lean drafting. The package is licensed under Apache-2.0.
