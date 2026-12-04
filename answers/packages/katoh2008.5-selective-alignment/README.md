# Selective multiple alignment from a weighted ensemble

This package partially answers **katoh2008.5**. It gives an exact way to retain
supported columns and abstain on uncertain rows or regions. On \(m\) rows,
exact-column marginals above \(1-1/m\) can all be retained together. The
threshold is sharp, and strongly connected components separate the remaining
optimization into independent subproblems.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work](SOURCE_AUDIT.md)
- [Exact decoder](checks/decode.py) with [independent checks](checks/verify.py)
- [Draft Lean targets](lean/SelectiveAlignment/Main.lean) and
  [standalone Palomar archive](submission/palomar-submission.tar.gz)

Run with Python 3.10 or later and no external Python package.

    python checks/decode.py checks/example.json
    python checks/verify.py

The input lists row lengths, a false-retention penalty, and a finite probability
ensemble of full alignments. Represent each column as a list of
\([\,\text{row},\text{position}\,]\) pairs in zero-based coordinates and give
probabilities and penalties as rational strings. Every full alignment places
every residue once in increasing row order. Output lists the accepted columns
with exact support, retained row indices, and the abstained half-open intervals
for each original row. If several compatible sets minimize risk, the decoder
returns one optimum. It discards zero-gain candidates.

The guarantee is relative to the input distribution and exact column loss.
Ensemble inference from raw strings and calibration to evolutionary homology
remain outside the result. Large strongly connected components still require
exponential computation in this reference implementation.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The ten theorem targets have explicit
proof placeholders. Lean and Comparator runs were deferred. Each source project
and the standalone archive contain the manuscript, code, and synthetic checks.

Kazutaka Katoh and Hiroyuki Toh posed the question. The Project Lead directed the
research, and OpenAI Codex assisted with the derivation, software, checks, paper,
and Lean draft. See [LICENSE](LICENSE).
