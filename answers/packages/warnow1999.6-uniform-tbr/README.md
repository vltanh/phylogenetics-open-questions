# A uniform parsimony margin against tree bisection and reconnection

A [draft manuscript](docs/paper.pdf) for `warnow1999.6`. For every
binary unrooted generating tree under the Cavender–Farris model with
common edge-flip probability $0<p\le 1/100$, every distinct tree reachable
by one TBR move has expected parsimony score at least $2p/5$ larger per
site. The failure probability across all such moves is at most
$16n^3 e^{-mp/100}$ after $m$ independent sites. The global comparison
against arbitrary rivals remains open for this draft.

Warnow poses the caterpillar question in §5.3, item 3 (manuscript p. 30).
The draft compares its hypotheses with Steel's global sufficient condition
(Theorem 1(A)), Robinson and Housworth's state-estimation bounds, the NNI
results in Kim, Fischer, and the earlier catalogue PR #703, and the different
short-branch regime of Štefankovič and Vigoda.

The [TeX source](docs/paper.tex) and [PDF](docs/paper.pdf) are included.
Run `python checks/verify.py` to reproduce the exact inequalities and
enumerations of the minimum graph score over internal assignments and the
independent-flip law on four pairs. The cases include one moved attachment
with a singleton opposite component, one moved attachment with a longer
path, and both attachments moved. They check 656 leaf patterns and two
rational probabilities.

## Lean and Palomar

[Standalone source archive](submission.zip) contains the Lake project
at its root, the Challenge, Solution, Comparator configuration, metadata,
license, manuscript and arithmetic checks. The paper package's copy of
the project is in [lean/](lean/). Lean and all Mathlib dependencies are
pinned. Lean compilation and Comparator were deferred.

The Challenge states both conclusions of Theorem 1 and the minimum-score interpretation of the Fitch recurrence. The binary
display stores two rooted components at an actual connecting edge. Edge
bipartitions identify unrooted topologies. The move witness stores the
subtrees attached along the simple path to a new attachment. The finite
law enumerates independent edge flips, including the flip across the
actual connecting edge. The [proof inventory](docs/REPORT.md) lists the
six unfinished library proofs and the representation bridges they require.

The-Anh Vu-Le directed this research and maintains the package. OpenAI
Codex developed the argument and wrote the manuscript, checks, and Lean
draft. Tandy Warnow posed the source question. See [credits](docs/CREDITS.md).
