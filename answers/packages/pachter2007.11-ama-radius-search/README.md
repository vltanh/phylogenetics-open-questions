# Certified metric-radius search for expected alignment accuracy

Schwartz proposes using the metric structure of alignment accuracy to guide nucleotide alignment search. This draft supplies a certified radius for global optimization, a lower bound outside any radius, and an exact decoder within a radius for the native AMA loss at gap factor one. Distance-constrained projected pair suffixes provide an A* bound that shares the remaining distance budget across pairs. The algorithm can return the first improving hop or stop with a certified objective gap.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](SOURCE_AUDIT.md)
- [Exact decoder](checks/ama_radius.py) and [independent checks](checks/verify.py)
- [Draft Lean](lean/AMARadius/Main.lean), [pinned dependencies](lean/lake-manifest.json) and [Palomar metadata](lean/palomar/AMARadius/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python checks/verify.py` with Python 3.10 or later and no third-party dependencies. The check compares 320 completed and interrupted searches to exhaustive MSA enumeration, verifies 239 pair-suffix entries and 546 consistency inequalities, and checks synthetic nucleotide posterior tables obtained by enumerating paths of a normalized pair HMM. A coherent three-row example has its first improving hop at distance 12.

Construct a `Problem` with row lengths, a full anchor display and match-posterior tables for every pair of rows. A column of a display is a tuple of the row indices that consume a residue in it. Table entries can be exact fractions. Use `search(problem)` for a global certificate or give `radius` to restrict the search. `max_expansions` caps the number of A* expansions and returns the current feasible loss, ball lower bound and global lower bound. `first_improvement` returns the minimum AMA distance permitting a lower-loss endpoint, or a certificate that the anchor is optimal. The full prefix search remains exponential in the number of rows. A distance-constrained endpoint does not certify a monotone trajectory of original single-residue edits.

Ariel Shaul Schwartz posed the metric-search question. The-Anh Vu-Le directed the work. OpenAI Codex contributed the bounds, exact algorithms and examples, verification code, manuscript and draft Lean. All seven Lean proofs have explicit placeholders. Lean and Comparator compilation were deferred.
