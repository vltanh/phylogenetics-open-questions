# Certified triple selection from pairwise alignment costs

Draft partial answer to [`colbourn2007.1`](../../../questions/colbourn2007.1.json).
The method brackets the gain of each exact three-row alignment using
pairwise residual costs for selected residue orders and feasible merges
of two pair traces. The packing comparison cancels shared triples, so it
can prove optimality before all gains are known and gives a certified
regret bound when it stops under a budget.

The prototype certified an exact strongest packing in each of eight
synthetic instances with 111 of 448 possible exact triple queries.
Two triples with the same ordered pair scores and row lengths have
different gains, and the new interval tests distinguish them exactly.
The worst-case number of exact queries can still reach the number of
unresolved triples. Optimal query schedules and large benchmark
runtimes remain open.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Pinned Lean and standalone Palomar source](SUBMISSION.md)

Run `python3 checks/verify.py` for the exact synthetic checks. Nine theorem
proofs in the Lean draft are unfinished. Lean and Comparator compilation
were deferred.
