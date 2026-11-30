# The leading factorial exponent of matching coalescent histories

**Status: Claimed.** Question [`disanto2015-coalescent.2`](../../questions.tsv), in *Gene-tree discordance and limits of species-tree inference*. The strengthened finite theorem is proved in the paper and has a complete, independently source-reviewed Lean proof draft. **Lean was not compiled or kernel checked.**

The original question asks for a matching species-tree family with faster history growth than lodgepoles. **Its yes/no answer already follows from Disanto–Munarini (2019), §4.1, Figure 11**, as the catalogue itself records. We explicitly credit that prior answer. Our new claim is the optimal leading exponent for the maximum over all matching trees:

\[
\lim_{n\to\infty}\frac{\log M_n}{n\log n}=1.
\]

## Result

For every core size `b ≥ 1` and stem size `k ≥ 0`, a recursively balanced core with `b` leaves, extended above its root by `k` new leaves, has

\[
H\ge\frac{b(k+1)^{b-1}}{4^{b-1}}.
\]

For every integer `r ≥ 3` and **every** `n ≥ (4r)^r`, this yields an `n`-leaf tree with

\[
H^r\ge n^{(r-2)(n-1)}.
\]

Every matching tree also satisfies `H ≤ (n−1)^(n−1)`. These finite bounds imply the displayed limit. Taking `k = floor(n/log n)` gives the explicit lower scale `log H ≥ n log n − n log log n − O(n)`.

The proof counts bounded integer heap labelings on the core, bounds their hook product uniformly for every balanced core size, and **injects them into actual ancestry-preserving coalescent histories**. The Lean model does not replace the desired history set with a recurrence or assume the lower bound as a hypothesis.

The balanced-core/caterpillar-stem idea is known from Rosenberg (2013). Fixed-core asymptotics are known from Disanto–Rosenberg (2016). The claim concerns a growing core and a uniform quantitative estimate. It does not identify the exact maximizing shape or sharp second-order asymptotics, and makes no counting-hardness or gene-tree probability-complexity claim.

## Deliverables

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Draft paper, proofs, prior-answer attribution, numerical comparison |
| [RESEARCH.md](RESEARCH.md) | Repository and primary-literature audit; novelty boundary |
| [VERIFICATION.md](VERIFICATION.md) | What was checked and what was not |
| [THEOREM_MAP.md](THEOREM_MAP.md) | Exact paper-to-Lean correspondence |
| [lean/HistoryGrowth](lean/HistoryGrowth) | Concrete definitions and complete proof draft |
| [lean/palomar/HistoryGrowth](lean/palomar/HistoryGrowth) | Definitions-only Challenge, supplied Solution, Comparator and v0.4 metadata |
| [checks/verify.py](checks/verify.py), [checks/results.json](checks/results.json) | Independent exact checks and reproducible counts |
| [question.json](question.json) | Unmodified catalogue row at the audited base commit |

The project follows `fischer2025-perfect.3-fixing-taxon-extremum`, with the same Lean/Mathlib release pin. Submission packaging and validation commands are supplied in `checks/`; the prepared archive is a handoff artifact, not a Palomar submission or acceptance.

The [submission archive](submission.zip) contains the complete source project and paper.
Use `disanto2015-coalescent.2-extremal-history-growth/lean` as the Palomar project path.
[MANIFEST.sha256](MANIFEST.sha256) records every source hash, and
[submission.sha256](submission.sha256) records the archive hash.

## Reproduce the executable checks

From this directory:

```sh
python checks/verify.py --output /tmp/history-growth-results.json
python checks/verify.py --taxa 127
python checks/check_package.py
```

The first command independently enumerates small actual edge maps, checks the heap injection, verifies balanced-core hook inequalities and lower bounds, and tests the finite exponent transfer with exact integers. The second constructs and counts a chosen example. The results file contains exact counts, not just rounded logarithms.

The package check uses `PyYAML` and `jsonschema`; the mathematical verifier uses only
Python's standard library. After an intentional source change, rebuild the archive
with `python checks/package.py`, then rerun `python checks/check_package.py`.

For future Lean verification, after installing the pinned toolchain/dependencies, run `lake build` in `lean/`, then run `lake env lean scripts/Audit.lean`. Neither command was run for this draft. The Challenge intentionally contains 11 proof holes; the library and Solution contain none. Comparator and Nanoda remain unrun.

## Review and authorship

The mathematical argument, manuscript, code and checks were drafted by AI agents under the repository maintainer's research request. Separate agents reviewed the concrete model, injection, arithmetic transfer and pinned Mathlib APIs. No person has reviewed the proof line by line, and no kernel verification is claimed. See [VERIFICATION.md](VERIFICATION.md) for the precise boundary.

## Principal sources

- Disanto and Rosenberg (2015), original question: <https://doi.org/10.1089/cmb.2015.0015>.
- Disanto and Munarini (2019), published pitchfork encoding: <https://doi.org/10.1007/s42452-019-0564-7>.
- Rosenberg (2013), caterpillar-like families and balance/depth: <https://doi.org/10.1109/TCBB.2013.123>.
- Disanto and Rosenberg (2016), fixed-seed asymptotics: <https://doi.org/10.1109/TCBB.2015.2485217>.

Apache-2.0, following the reference directory.
