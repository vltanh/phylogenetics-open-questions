# Counting quartet supertrees and their splits by colour cuts

Each quartet gives two edges with one colour. A binary tree displays the quartet system exactly when no tree split crosses both edges of a colour. An exact count-and-support algorithm computes allowed cuts, counts binary trees and obtains every split support by a reverse transform. It tests compatibility, definitiveness and identification of a possibly unresolved tree.

The solver takes (O(m+n^2 2^{n-1})) integer arithmetic operations and (O(n2^{n-1})) working entries on (n) taxa and (m) quartets. The manuscript also transfers parsimonious hardness to the graph problem. Bryant’s earlier explicit decomposition-table approach and Bonet et al.’s reduction are credited separately.

- [Paper](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Research audit](docs/RESEARCH.md)
- [Solver](src/quartet_counts.py) · [Independent graph checks](checks/verify.py) · [Palomar draft correspondence](SUBMISSION.md)
- [Standalone source archive](submission.zip) · [SHA-256](submission.zip.sha256)

Run from the package directory.

```sh
python -B src/quartet_counts.py checks/example.json
python -B checks/verify.py
```

The solver takes objects containing `n`, a list `quartets` of four-label rows `[a,b,c,d]` denoting `ab|cd`, and an optional anchor. Labels are integers from 0 through `n-1`. Splits with positive counts are reported by their side away from the anchor. The witness is the rooted binary expression obtained after removing the anchor leaf.

Stefan Grünewald, Peter J. Humphries and Charles Semple introduced the graph and posed the question. The-Anh Vu-Le directed the work. Codex assisted with proof development, writing, the executable checks and the Lean draft. Lean and Comparator were deferred.
