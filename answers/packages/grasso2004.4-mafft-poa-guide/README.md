# MAFFT-guided Progressive POA

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The adapter gives the original Progressive POA graph merger a guide tree computed by MAFFT. It encodes a rooted binary tree with exactly one ranked input score per internal node. This construction reproduces the guide even when POA supplies fallback scores on adjacent indices. The Python wrapper checks the actual POA join trace and the ungapped output sequences.

## Reproduce

The pinned upstream programs are [MAFFT 7.526 Linux portable](https://mafft.ddbj.nig.ac.jp/alignment/software/mafft-7.526-linux.tgz), SHA-256 `bf59d016f1b2030bc7fc83b7715ae1f0823570de3bd059c26eb522a72f9c2952`, and [POA 2.0, 20060928](https://deb.debian.org/debian/pool/main/p/poa/poa_2.0+20060928.orig.tar.gz), SHA-256 `d98d8251af558f442d909a6527694825ef6f79881b7636cad4925792559092c2`. The archive contains no third-party binaries or source. On a recent GCC build of POA, run `make poa CFLAGS='-O2 -fcommon -std=gnu89 -DUSE_WEIGHTED_LINKS -DUSE_PROJECT_HEADER -I.'` from its source directory.

```sh
python checks/mafft_poa.py proteins.fa aligned.fa \
  --mafft /path/to/mafft-linux64/mafft.bat \
  --poa /path/to/poaV2/poa --matrix /path/to/poaV2/blosum80.mat
```

The default uses MAFFT's six-mer guide. Pass `--mode parttree` for the MAFFT PartTree guide. Input is ungapped protein FASTA over the standard twenty-residue alphabet. Output is a new FASTA file. The wrapper uses scratch space under the home directory by default. Use `--scratch` to supply a different on-disk scratch directory.

`python checks/verify.py` tests 32,155 guides against sparse and dense score schedules. `checks/benchmark.py` uses the same `--mafft`, `--poa`, `--matrix` and `--scratch` arguments. The recorded `checks/benchmark.csv` gives timings and planted residue-pair precision/recall. At 96 and 192 sequences, the hybrid was faster in these tests. Quality varied across the families. The stock POA release retains quadratic score storage capacity. The Python wrapper removes the separate all-pairs alignment stage used by its default guide.

Four Lean theorems state the score count, postorder replay, nonpositive fallback invariance and edge-count lower bound. All four proofs remain unfinished. Lean compilation and Comparator are deferred. [Credits and theorem map](docs/CREDITS.md)
