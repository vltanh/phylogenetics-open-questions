# Mixed-branch-length likelihood optimization

The original M3L likelihood sums over independent branch-length classes on the same topology for each site and takes the product over sites. In linked GHOST, classes have independent branch lengths and weights and share the substitution matrix and stationary frequencies. With a shared JC69 model the two programs fit the same finite mixture likelihood. The unlinked GHOST model also permits class-specific substitution parameters. [Kolaczkowski and Thornton, Methods and Discussion](https://doi.org/10.1093/molbev/msn042) · [Crotty et al., The GHOST Model](https://doi.org/10.1093/sysbio/syz051)

The published IQ-TREE implementation uses site responsibilities to construct per-class weighted fixed-tree objectives and estimates a class's weight by the mean responsibility. Newton–Raphson optimizes branch lengths. With class-specific substitution parameters, BFGS fits those parameters in the M-step. The tree search evaluates NNI candidates with repeated branch-only optimization before full parameter re-estimation. Linked GHOST was fitted to a published 16-taxon, 187,026-site alignment from 248 genes. This is evidence of practical scale. The optimizer is heuristic over topologies. [Crotty et al., Model Parameter Estimation for a Fixed Tree, Tree Search, and Empirical Data Sets](https://eprints-dev5.cs.univie.ac.at/6298/1/syz051.pdf)

## Synthetic build and score check

`checks/generate.py` produces two toy alignments on balanced trees under a shared JC model with alternating longer terminal edges by class. It also writes the same fixed topologies for both programs as plain and class-length Newick, plus FASTA and sequential PHYLIP alignments. Run it from any scratch directory. No external sequence data are needed.

| Taxa | Sites | IQ-TREE fixed-tree log likelihood | Archived M3L fixed-tree log likelihood |
| ---: | ---: | ---: | ---: |
| 8 | 800 | −5832.8567 | −5880.287696 |
| 32 | 8,000 | −217267.1527 | −218204.640961 |

IQ-TREE's fixed-tree runs reported 0.0085 and 0.2476 seconds elapsed in this environment. The 32-taxon topology search with 20 nonimproving iterations as its stop setting took 17.18 seconds and reported log likelihood −217267.1526. The M3L Unimax fixed-tree run on 32 taxa reported a total of 22 seconds and also ran aLRT. The initializations, run termination and support calculations differed, so the elapsed times do not estimate an optimizer-only speedup. A separate M3L BFGS run on eight taxa hit a 45-second limit with recurring iteration-limit messages. Both M3L fixed-tree likelihoods above were independently reproduced by standard JC pruning on the returned class trees. Weights rounded to the six decimals in the M3L log gave −5880.28769633 and −218204.64096237.

The IQ-TREE 2.3.6 Linux Intel release asset has SHA-256 `47389ea3b32c5fb61fba1a2b65c0ea057467d71f39a51fc4c4624927f200786d`. M3L was built from the Google Code source archive, SHA-256 `64ec28fbc4b62317ed08aa8af85cfa8e8cf23cb0abf981e75f2c92619b68f5c6`. Its `version` file is `179M`. This archived derivative adds sequential Brent, BFGS and simulated-annealing modes. It is a later PhyML fork of M3L. [IQ-TREE release](https://github.com/iqtree/iqtree2/releases/tag/v2.3.6) · [M3L archive](https://storage.googleapis.com/google-code-archive-source/v2/code.google.com/m3l/source-archive.zip)

For the archived build, compile the C translation units listed in `src/Makefile.am` with `-DUNIX -DPHYML -DDEBUG -fcommon -O3` and link `gsl`, `cblas`, `blas` and `m`. The audit used locally extracted GSL 2.9 and CBLAS/BLAS 3.12.1, without changing installed libraries. Compiler compatibility options allowed the old sources' implicit declarations and pointer conversions. The source archive includes the upstream program's license and source list. [GSL](https://www.gnu.org/software/gsl/)

```sh
iqtree2 -s toy-32.fasta -te toy-32.nwk -m JC+H2 -seed 1064 -nt 1 --prefix toy-32-fixed
iqtree2 -s toy-32.fasta -m JC+H2 -seed 1064 -nt 1 -nstop 20 --prefix toy-32-linked
m3l-bin -i toy-32.phy -q -d nt -m JC69 -c 1 --bl_mixtures 2 \
  --bl_mixture_wts '[0.5,0.5]' --opt_algorithm 0 -o lr -u toy-32-splitstart.nwk \
  --r_seed 1064 --run_id archive-jc-h2-split
python3 checks/score_mixture.py toy-32.fasta toy-32.phy_phyml_mixtrees_archive-jc-h2-split.txt 0.496570 0.503430
```

Bryan Kolaczkowski and Joseph W. Thornton developed M3L and posed the question. Stephen M. Crotty, Bui Quang Minh, Nigel G. Bean, Barbara R. Holland, Jonathan Tuke, Lars S. Jermiin and Arndt von Haeseler developed GHOST. The-Anh Vu-Le directed the catalogue work. OpenAI Codex checked the definitions, reconstructed the archival build and ran the synthetic audit.
