# Local completion of missing entries for root-known galled-trees

Partial draft for [gusfield2004-optimal.5](../../../questions/gusfield2004-optimal.5.json). A possible-conflict graph partitions the sites into independent completion problems. Within each part, maximal partial row types suffice. Adjacent identical partial columns can be compressed and recovered. The algorithm finds a feasible completion with the minimum number of galls, and its exponential term depends on the largest number of missing cells in one part's retained row types.

- [Reference completion solver](local_completion.py) and [exact checks](checks/verify.py), run with `python3 checks/verify.py`
- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source and prior-work audit](RESEARCH.md)
- [Draft Lean statements](lean/LocalCompletions/Main.lean) and [Lean notes](lean/README.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256 checksum](palomar-source.zip.sha256)

The Python function `solve(rows, root)` takes equal-length strings containing `0`, `1` or `?`. It uses the supplied binary ancestral row, or the all-zero row if omitted. A successful result contains the minimum gall count and all completed rows in original order. The paper obtains the network from those rows by invoking the published complete-data constructor. The Python solver supplies the completed matrix and cost. Complexity for unrestricted missingness with known root and practical performance on large data remain open.

Dan Gusfield, Satish Eddhu and Charles Langley posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the reductions, implementation, checks, draft Lean and Palomar files.
