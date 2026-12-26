# When local alignment refinement cannot improve COFFEE

Draft partial answer to [`layeb2006.3`](../../../questions/layeb2006.3.json).
A fixed proposed block can be skipped whenever a pairwise upper bound proves
it cannot increase the complete alignment score. The bound accounts for the
unchanged outside and covers both lengths suggested by the source papers.
Two endpoint tests can certify the same block for all subsequent incumbent
scores in an interval. An exact sparse pair solver takes
`O((h+1) log(h+2))` arithmetic operations for a single collinear library
with `h` supported position pairs.

On 200 synthetic blocks, the screened sweep used one exact local oracle call
and matched the fully enumerated best single replacement under both length
conventions. The bound concerns improvement of the stated objective over
fixed block moves. Native genetic population dynamics, end-to-end runtime
and external alignment accuracy remain to be tested.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Pinned Lean and standalone Palomar source](SUBMISSION.md)

Run `python3 checks/verify.py` for exact sparse and dense pair comparisons, brute
force multirow bounds and complete sweep replays. Lean compilation and
Comparator were deferred. Eight draft theorem proofs are unfinished.
