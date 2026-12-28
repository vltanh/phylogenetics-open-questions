# Direct BFGS and XRATE EM for empirical matrix estimation

Le and Gascuel's estimation procedure alternates tree and rate-category
updates with a reversible replacement-matrix fit by XRATE EM. Their
Discussion, p. 1317, asks for faster or more robust fitting, including
different optimization principles. Dang et al. give a later deployed
version of the same XRATE-based procedure. [Le and Gascuel, 2008](https://doi.org/10.1093/molbev/msn067) · [Dang et al., 2011, p. 2759](https://doi.org/10.1093/bioinformatics/btr435)

QMaker changes the matrix-fitting optimizer to BFGS for the 189
exchangeability ratios and 19 stationary-frequency parameters. The
outer algorithm also changes the treatment of site rates and the
tree-building software. Minh et al. trained on the original 3,412
Pfam alignments and replaced BFGS with EM in one ablation of the new
pipeline (Q_EM). Q.LG, the direct fit, had higher held-out likelihood
on 294 of the 500 original test families. Table 1 also documents
multicore support. Their 28-hour Q.LG run on 36 cores is whole-pipeline
timing. Matched solver-level speed and numerical robustness across
starting points remain open. [Minh et al., 2021, Table 1, Eq. (1) and pp. 1050–1051](https://doi.org/10.1093/sysbio/syab010)

## Native fixed-shape check

The included alignment has six synthetic rows and 200 sites. The
same topology and relative branch lengths are supplied to both
programs. There is one rate category. XRATE fits the absolute
scale implicitly through its estimated generator. IQ-TREE estimates
a single branch multiplier for a mean-one generator. These two
representations permit the same model family, subject to the
programs' numerical bounds. Starting matrices, convergence
tests, and phylogenetic likelihood kernels are program-specific.

Use XRATE from DART commit
`ae1ae7f9a2854cdcd47578a34d94a551ca7e0e07` (built with
`./configure` followed by `make -j1 xrate`). Set `DART_PATH` to
that checkout. Use the official IQ-TREE 2.3.6 Linux Intel binary
whose archive SHA-256 is
`47389ea3b32c5fb61fba1a2b65c0ea057467d71f39a51fc4c4624927f200786d`.

```sh
python3 prepare.py "$DART_PATH/grammars/nullprot.eg"
"$DART_PATH/bin/xrate" -g nullprot.eg -t xr-trained.eg -mr 100 -mi 0.00000001 --noannotate input.stk > xr-out.stk 2> xr.log
iqtree2 -s input.fasta -te tree.nwk -blscale -m GTR20+FO -nt 1 --seed 1317 --prefix bfgs
python3 prepare.py --export xr-trained.eg
iqtree2 -s input.fasta -te xr-scaled.nwk -blfix -m xr-reversible.paml -nt 1 --seed 1317 --prefix rescored
```

XRATE reported −2682.32 bits in 0.26 seconds. Its fixed grammar
contributes 201 bits of negative log-probability for a 200-column
alignment. After removing this term, the phylogenetic log likelihood
was −1719.92 in natural-log units. The export computes exchangeabilities
from the emitted reversible generator and absorbs its mean rate
into the branch lengths. IQ-TREE scored that exported fit at
−1719.5765 and reached −1677.3521 in 2.19 seconds with BFGS. The two
scores for the XRATE fit differ by about 0.34 in total. This comparison
uses the rounded matrix and distinct numerical likelihood engines.
Both final scores put the BFGS fit ahead on this training fixture.
The small alignment and program-specific stopping rules limit this
timing to the observed runs. [XRATE source](https://github.com/ihh/dart/tree/ae1ae7f9a2854cdcd47578a34d94a551ca7e0e07) · [IQ-TREE release](https://github.com/iqtree/iqtree2/releases/tag/v2.3.6)
