# Exact NNI refinement of an ASTRAL-X tree

This draft answers [astral-x.2](../../../questions/astral-x.2.json) for nearest-neighbor interchange. It initializes all NNI gains for the starting ASTRAL-X topology in $O(L\log^3 n)$ arithmetic operations and uses $O(L+n)$ space, where $L$ is the number of gene-tree leaf occurrences and $n$ is the number of species. After accepting a move it recomputes at most five edge tallies in $O(L+n)$ time. It ends at an unrestricted NNI local optimum for the source's unweighted quartet score. It handles unrooted binary single-copy gene trees that can omit taxa.

## Run

With Python 3.10 or later, supply one starting tree and a file with one input gene tree per line. Use the same gene trees and taxon names as in the ASTRAL-X run.

```sh
python -B code/run.py astral-x-tree.nwk genes.nwk > refined-tree.nwk
python -B checks/verify.py
```

The command writes the output topology in Newick format and reports the move count and quartet gain on standard error. An optional `--max-moves` gives a budget. The topology depends only on the gene splits, so the reader ignores branch lengths and internal labels. The executable is a reference implementation. Its arithmetic bounds and synthetic checks leave production resource use and large-instance wall time unmeasured.

Read the [manuscript](docs/paper.pdf), [research note](RESEARCH_NOTE.md) and [verification record](VERIFICATION.md). The [standalone archive](palomar-source.zip) contains a pinned uncompiled draft Lean project, all seven unfinished paper-aligned statements, the manuscript and the executable checks. See the [archive checksum](palomar-source.sha256).

The-Anh Vu-Le directed the research. OpenAI Codex contributed the mathematical arguments, manuscript, reference code, checks and Lean draft. Saha and Bayzid formulated the motivating question. The cited authors developed the preceding quartet-scoring and search methods.
