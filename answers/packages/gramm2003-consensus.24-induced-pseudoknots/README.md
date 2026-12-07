# Induced arc-preserving subsequences for Rivas-Eddy pseudoknots

A binary arc-complete parse with at most two runs per fragment suffices for fixed-parameter LAPCS in the two deletion budgets and for polynomial-time APS. The Rivas-Eddy class admits such a parse for the first input. The second annotation may be any arc matching. Both the presence and absence of arcs between retained positions are preserved.

Given the parse, banded LAPCS takes $\widetilde O(m+n(k_1+k_2+1)^8 3^{k_2})$ time and APS takes $O(n(m+1)^6+(m+1)^2)$ time. A parser takes $O((n+1)^6)$ time when a parse is required.

[Manuscript (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/sources.md) · [Lean scope](LEAN.md) · [Standalone archive](palomar-source.zip) · [SHA-256](palomar-source.zip.sha256)

Run `python checks/verify.py` to compare the cut-mask recurrence with exhaustive induced subsequence matching.
