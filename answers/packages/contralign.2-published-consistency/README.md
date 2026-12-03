# Published probabilistic consistency in CONTRAlign

CONTRAlign §4, p. 172 proposes extending its pair conditional random field to multiple alignment through ProbCons. The authors' released CONTRAlign software already makes that extension. Both releases below compute the conditional pair model's residue-match marginals by forward–backward and use probabilistic consistency before merging profiles up a guide tree. [CONTRAlign paper](https://doi.org/10.1007/11732990_15), [ProbCons Methods §§1–3 and 5, pp. 336–338](https://doi.org/10.1101/gr.2821705)

- In the 1.04 archive, InferenceEngine.cc lines 329–362 compute match marginals by summing over match states. Main.cc lines 148–195 obtain the sparse pair tables, call ProbabilisticConsistency and pass the transformed tables into the progressive routine. Consistency.cc lines 71–113 give the sequence-weighted update, and Tree.cc lines 49–57 recursively merge child profiles. The optional refinement uses the same transformed tables. [CONTRAlign 1.04 source](https://contra.stanford.edu/contralign/contralign_v1_04.tar.gz)
- In the 2.01 archive, src/ComputationEngine.ipp lines 617–630, 653–664 and 709–727 give the corresponding pipeline. On retained cells, src/ProbabilisticConsistency.ipp lines 30–51 and 61–98 compute the ProbCons update: two copies of the direct matrix plus one product via each other sequence, all divided by the number of sequences. src/SparseMatrix.ipp lines 143–184 preserve the previous support. src/Progressive.ipp lines 39–118 and 127–215 build a guide tree from table sums and score profile-column matches by sums of transformed residue-pair entries. The manual §§5.1 and 5.1.3, pp. 9 and 13, documents predictive multiple alignment, probabilistic-consistency iterations and the progressive default. [CONTRAlign 2.01 source](https://contra.stanford.edu/contralign/contralign_v2_01.tar.gz), [User manual](https://www.phylo.org/tools/obsolete/contralignManual.pdf)

The release pipelines meet the proposed algorithmic task. ProbCons §3 presents consistency as a heuristic for re-estimation, so these constructions supply residue-pair match scores for decoding. A joint probability law on multiple alignments or an empirical gain is outside the proposal. Probalign §2.3 and MUMMALS also use alternative posterior sources with consistency. The CONTRAlign releases provide the decisive evidence because their inputs are specifically the pair-CRF marginals. [Probalign](https://doi.org/10.1093/bioinformatics/btl472), [MUMMALS](https://doi.org/10.1093/nar/gkl514)

## Verification

Both source archives built with GCC 16.2.1 using legacy C++ compatibility flags and no source patches. The 2.01 archive's help banner identifies itself as 2.00. The download page, manual and digest identify the audited archive. On a synthetic triplet, the independently recomputed masked matrix-product update matched all 115 printed entries within 0.000001. On the synthetic rows WSAA, TIT and TCSW, changing --pc_iters from 0 to 1 moved the gap in the second output row from -TIT to TIT-. The 1.04 executable also returned multiple alignments with and without consistency.

The 2.01 reproduction uses a protein build. Run the two posterior commands on a FASTA file with the rows ACGSDHIK, ACGTDHIK and ACGDHIK, named a, b and c. The resulting three files at each prefix contain the match-score tables.

    make MODEL_TYPE=-DRNA=0 CXX_FLAGS='-std=gnu++11 -O1 -fpermissive -include cstdint -include cstring -include cstdlib -include climits'
    ./contralign predict synthetic.mfa --pc_iters 0 --sc_iters 0 --pairwise --posteriors 0.000001 raw
    ./contralign predict synthetic.mfa --pc_iters 1 --sc_iters 0 --pairwise --posteriors 0.000001 propagated

Archive digests (SHA-256).

    046331c5516578c4a9587adcd0ecd7d51bc59e7734017933d935ea7273a14c12  contralign_v1_04.tar.gz
    7ddaf41601ebf1e3867b30c05406d3e0ae9ea30cd3055f7118a2440251137211  contralign_v2_01.tar.gz

All-state searches for the stable ID and CONTRAlign found no earlier answer. The repository's earlier screening mentions software documentation, and the nearby probabilistic-consistency PRs #242 and #1142 address compact anchor sampling and motif detection, respectively. Catalogue validation and tests passed. This literature record derives Solved status from the published implementation.
