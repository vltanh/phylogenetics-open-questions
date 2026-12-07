# Exact NNI refinement of an ASTRAL-X tree

The refinement scores both alternatives at every internal edge of a supplied seed under the unweighted ASTRAL-X quartet objective. For total leaf occurrences \(L\) and seed taxa \(n\), it initializes in \(O(L\log^3 n)\) arithmetic operations and uses \(O(L+n)\) structural words. Each accepted move needs at most five fresh tallies. Heap work is amortized in the reference implementation. An unrestricted run ends at an NNI local optimum. [Question](../../../questions/astral-x.2.json) · [Manuscript](docs/paper.pdf)

With Python 3.10 or later, use unrooted binary single-copy gene trees in Newick format. Provide one complete gene tree per line. Individual genes may omit taxa. Their union must cover the seed exactly.

```sh
python -B code/run.py astral-x-tree.nwk genes.nwk > refined-tree.nwk
python -B checks/verify.py
```

The CLI writes the topology to standard output and reports the move count and quartet gain on standard error. Use `--max-moves` for a budget. Branch lengths and internal labels are ignored. [Source archive](palomar-source.zip) · [Checksum](palomar-source.sha256) · [Verification](VERIFICATION.md)
