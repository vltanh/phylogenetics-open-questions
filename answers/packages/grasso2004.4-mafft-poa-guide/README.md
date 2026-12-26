# MAFFT-guided Progressive POA

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone source](submission/source.tar.gz)

The adapter gives the original Progressive POA graph merger a guide tree computed by MAFFT. It encodes a rooted binary tree with one ranked score per internal node. The score order reproduces the guide in the presence of POA fallback scores on adjacent indices. The wrapper checks the native join trace and the ungapped output sequences.

## Reproduce

The pinned upstream programs are [MAFFT 7.526 Linux portable](https://mafft.ddbj.nig.ac.jp/alignment/software/mafft-7.526-linux.tgz), SHA-256 `bf59d016f1b2030bc7fc83b7715ae1f0823570de3bd059c26eb522a72f9c2952`, and [POA 2.0, 20060928](https://deb.debian.org/debian/pool/main/p/poa/poa_2.0+20060928.orig.tar.gz), SHA-256 `d98d8251af558f442d909a6527694825ef6f79881b7636cad4925792559092c2`. On a recent GCC build of POA, run `make poa CFLAGS='-O2 -fcommon -std=gnu89 -DUSE_WEIGHTED_LINKS -DUSE_PROJECT_HEADER -I.'` from its source directory.

```sh
python checks/mafft_poa.py input.fa aligned.fa \
  --mafft /path/to/mafft-linux64/mafft.bat \
  --poa /path/to/poaV2/poa --matrix /path/to/poaV2/blosum80.mat
```

The default uses MAFFT's six-mer guide. Pass `--mode parttree` for PartTree. Input is ungapped protein FASTA over the standard residue alphabet. Output is a new FASTA file. Use `--scratch` to choose where the wrapper writes intermediate files.

Run `python checks/verify.py` for sparse and dense simulated schedules. The native check `checks/verify_native.py` takes `--poa`, `--matrix` and `--scratch`. The benchmark `checks/benchmark.py` also takes `--mafft` and reports runtime and planted pair precision and recall on synthetic inputs. The stock merger retains quadratic score storage. Accuracy and relative runtime vary with the guide and the input.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The registered declarations cover score count, postorder replay with nonpositive fallback rows, and the minimum list length. [Theorem map](docs/CREDITS.md)
