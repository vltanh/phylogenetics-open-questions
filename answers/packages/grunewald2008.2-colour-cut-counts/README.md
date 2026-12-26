# Counting quartet supertrees and their splits by colour cuts

Each quartet gives two edges with one colour. A binary tree displays the quartet system exactly when no tree split crosses both edges of a colour. An exact count-and-support algorithm computes allowed cuts, counts binary trees and obtains every split support by a reverse transform. It tests compatibility, definitiveness and identification of a possibly unresolved tree.

The solver takes O(m+n² 2^(n-1)) integer arithmetic operations and O(n 2^(n-1)) working entries on n taxa and m quartets. The manuscript also transfers parsimonious hardness to the graph problem. Bryant’s explicit decomposition table supplies the counting precedent, and Bonet et al.’s bijection supplies the hardness transfer.

- [Paper](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Research audit](docs/RESEARCH.md)
- [Solver](src/quartet_counts.py) · [Graph oracle](checks/verify.py) · [Child decomposition oracle](checks/verify_independent.py) · [Lean correspondence](SUBMISSION.md)
- [Standalone source archive](submission.zip) · [SHA-256](submission.zip.sha256)

Run from the package directory.

```sh
python -B src/quartet_counts.py checks/example.json
python -B checks/verify.py
python -B checks/verify_independent.py
```

The solver takes objects containing `n`, a list `quartets` of four-label rows `[a,b,c,d]` denoting `ab|cd`, and an optional anchor. Labels are integers from 0 through `n-1`. Splits with positive counts are reported by their side away from the anchor. The witness is the rooted binary expression obtained after removing the anchor leaf.
