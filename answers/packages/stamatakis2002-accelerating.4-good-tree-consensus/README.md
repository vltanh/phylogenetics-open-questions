# Consensus from rearrangement-free likelihood searches

Section 6, p. 15, of Stamatakis et al. proposes running fastDNAml-style stepwise addition many times on the same alignment. Each worker receives a different sequence-input permutation, with ordinary rearrangements disabled. The resulting high-scoring trees can disagree even though the alignment is held fixed. The question asks how to extract and use the recurring topology information. It leaves the choice of likelihood cutoff or retained list size to the algorithm. [Stamatakis et al. (2002), §6 and reference 7](https://doi.org/10.1109/sc.2002.10016)

## Published resolution

Jermiin et al.'s method cited by the source accepts a Newick file of candidate trees. Its class I method uses PHYLIP CONSENSE to summarize shared bipartitions with the same weight for every candidate entry. Classes II–V use different weights based on the difference from the best log likelihood or the difference scaled by its estimated standard error. Their example of selecting candidates first uses a Kishino–Hasegawa comparison. The consensus operation itself takes the supplied tree list. [Jermiin et al. (1997), pp. 1296–1298 and Equations (1)–(4)](https://doi.org/10.1093/oxfordjournals.molbev.a025739)

The immediate follow-up specifies that CONSENSE can process the best trees from randomized, rearrangement-free AxML runs. Its §6 proposes refining the resulting consensus using PAxML. The results in Table 5 measure refinement of the best individual tree under their particular randomized screening workflow. [Stamatakis and Ludwig (2003), §6, “Solutions for Huge Trees” and Table 5](https://doi.org/10.1109/ipdps.2003.1213296)

The authors subsequently implemented the consensus step in RAxML. They sort the initial trees by their likelihood, compute a majority-rule consensus for every prefix from the top two trees through the full list, then evaluate and add each consensus tree to the list. The top-scoring candidate can be either a consensus or an original tree, and becomes the input to rearrangement. The authors report that some consensus candidates outscored the entire initial list in many experiments. The documented release generates randomized stepwise addition seeds with `dnapars` and evaluates likelihood with AxML. Earlier RAxML used likelihood-based stepwise addition without rearrangements, which the follow-up separately documents for the initial phase of its reported benchmarks. Since the consensus phase consumes a ranked tree list, it can process the exact outputs proposed in 2002. [Stamatakis, Ludwig and Meier (2004), SAC §3, Steps 1–3](https://doi.org/10.1145/967900.967940). [Stamatakis, Ludwig and Meier (2004), AxML Program Family §§2.3 and 4.2](https://doi.org/10.1002/cpe.817)

## Interpretation and reproducible check

For an unweighted list of $k$ trees with the same leaf labels, the majority tree keeps a bipartition present in strictly more than $k/2$ entries. The strict tree keeps the bipartitions present in all $k$. Counting one entry per permutation reports how often the specified search returned an edge on the fixed alignment. Counting one entry per distinct topology instead reports how often it occurs among the retained alternatives. Likelihood-rank filtering conditions either frequency further. Bootstrap proportions depend on resampled alignments, and Bayesian split probabilities depend on posterior weights. Formal topology comparisons such as AU require site-wise likelihoods under their statistical assumptions and concern the candidate set being tested. [Stamatakis (2014), §2.4, “Post-analysis of trees”](https://doi.org/10.1093/bioinformatics/btu033). [Shimodaira (2002), pp. 492–495, “Multiple Comparisons and the AU Test”](https://doi.org/10.1080/10635150290069913)

The included check uses a synthetic eight-taxon, 144-site alignment and an archived fastDNAml 1.2.2 executable. Both rearrangement radii are zero, with the same substitution ratio and base frequencies in all 24 permutation runs. The outputs form three distinct unrooted topologies with multiplicities 17, 6 and 1. Direct split counting agrees with RAxML's majority consensus on the top 3, 8 and 24 search outputs. The split with side $\{0,1,3\}$ occurs in 17 of 24 runs and in one of three distinct topologies. It appears in the run-weighted majority tree. Both the strict consensus and the majority tree with one vote per topology retain the other four splits. This checks the input and consensus stages on one synthetic instance. The historical claim about candidates improving likelihood is the authors' experimental finding.

The two source archives and checksums used for reproduction are listed below.

| Program | Source | SHA-256 |
| --- | --- | --- |
| fastDNAml 1.2.2 | [Debian source archive](https://deb.debian.org/debian/pool/main/f/fastdnaml/fastdnaml_1.2.2.orig.tar.gz) | `34690ec9a8e2fe1d86bea4a7cb10f7bc47e5e4c30719e1c9451210df4f160180` |
| RAxML 8.2.12 | [Source archive for the release tag](https://codeload.github.com/stamatak/standard-RAxML/tar.gz/refs/tags/v8.2.12) | `338f81b52b54e16090e193daf36c1d4baa9b902705cfdc7f4497e3e09718533b` |

From the directory holding the unpacked sources, build and pass the two executables and an existing disk-backed scratch directory to the check. The check used GCC 16.2.1 and Python 3.14.10.

```sh
make -C fastDNAml_1.2.2/source CC=cc CFLAGS='-O2 -std=gnu89'
make -C standard-RAxML-8.2.12 -f Makefile.SSE3.gcc 'CC=gcc -std=gnu11 -fcommon' raxmlHPC-SSE3
python /path/to/checks/verify.py fastDNAml_1.2.2/source/fastDNAml standard-RAxML-8.2.12/raxmlHPC-SSE3 /path/to/scratch
```

The all-state exact and semantic searches found no prior PR for `stamatakis2002-accelerating.4`. #1069 addresses how to select good input orders and #1074 addresses the parallel screen followed by full refinement. This record covers extraction and use of shared relationships once candidates are available. The original researchers and follow-up authors are credited in the citations. The-Anh Vu-Le directed the catalogue contribution and OpenAI Codex checked the sources and ran the reproduction.
