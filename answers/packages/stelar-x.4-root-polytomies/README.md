# Preserving multifurcating roots in STELAR-X

Work on [stelar-x.4](../../../questions/stelar-x.4.json).

STELAR-X v2.0.0 can preserve internal gene-tree polytomies during inference with its opt-in native flag. To preserve multifurcating roots too, add one synthetic sister leaf to each supplied rooted gene tree and to one administrative star on the union of taxa. The adapter preserves all old local S1 search transitions and adds only a known constant to the triplet objective. A complete observed gene tree is unnecessary.

- [Draft manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and release audit](docs/RESEARCH.md)
- [CPU reference adapter](src/root_polytomy_adapter.py) and [independent test](checks/verify.py)
- [Lean draft](lean/README.md) and [Palomar source](RootPolytomy-source.tar.gz)

Run the adapter with the released executable and a file of explicitly rooted one-line Newick gene trees:

```sh
python -B src/root_polytomy_adapter.py -i rooted-genes.tre -o species.tre --stelarx /path/to/stelarx
```

`python -B checks/verify.py` checks the pure score identity. Pass `--stelarx /path/to/stelarx` to replay the released CPU implementation. The release, its source commit and checksum are pinned in the source audit. The four Lean proofs are unfinished and compilation was deferred.
