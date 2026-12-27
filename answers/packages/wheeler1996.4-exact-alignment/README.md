# Direct optimization can score above fixed-alignment parsimony

Wheeler’s 1996 equal-cost down-pass costs 16 on the synthetic triple for every root and locally optimal traceback. The unique exact sum-of-pairs alignment has fixed-alignment parsimony cost 15 under the same unit costs. The quartet has minimum down-pass score 17 and a sum-of-pairs-optimal alignment with parsimony score 16. The global exact tree-alignment objective equals the minimum gap-as-state parsimony over all leaf alignments.

[Manuscript](docs/paper.pdf), [source comparison](docs/sources.md), and [Lean proofs](lean/ExactAlignment/Main.lean).

The exact edge-edit optimum is bounded above by fixed-alignment parsimony under the shared column costs. The displayed three- and four-tip alignments have their stated scores. The pair score of each initial cherry in the three-tip example is minimal. Every locally optimal trace on every three-tip rooted tree has the stated down-pass score. The down-pass score at every quartet root under every locally optimal traceback is at least seventeen. The converse global edge-alignment gluing theorem, the static score minima over all leaf alignments and the exact quartet root distribution have manuscript proofs and finite executable checks.

Run the exact integer checks from the package directory.

```sh
python checks/verify.py
python checks/review.py
```

The [source archive](palomar-source.zip) contains the manuscript, exact checks and pinned Comparator configuration. Its [checksum](palomar-source.zip.sha256) identifies the exact contents.
