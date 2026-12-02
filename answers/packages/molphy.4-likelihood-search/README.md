# Broader likelihood neighborhoods and alternative starts

This literature answer resolves the practical search question in [molphy.4](../../../questions/molphy.4.json). MOLPHY §3.4.3, pp. 49–50 defines the one-step move as a nearest-neighbor interchange (NNI) around an internal branch. The search makes repeated sweeps until none of these moves improves the score. Adachi and Hasegawa propose broader local neighborhoods and recommend trying several starting topologies, such as neighbor-joining trees from bootstrap resamples. [MOLPHY 2.3, §3.4.3](https://stat.sys.i.kyoto-u.ac.jp/titech/class/doc/csm96.pdf).

## The original instance

MOLPHY §5.3 analyzes 1,044 aligned ND2 nucleotide positions from 31 cichlids. The figure captions give the same HKY85 parameter setting, `α/β = 6.6`, for the three compared trees.

| Topology reported in MOLPHY | Log likelihood |
| --- | ---: |
| NJ start, Figure 5.20 | −7884.4 |
| After NucML local rearrangements, Figure 5.21 | −7879.7 |
| After exchanging *Tropheus moorii* and *Gnathochromis pfefferi*, Figure 5.22 | −7874.0 |

The text gives an improvement of 5.7 ± 9.4 for the transposed tree relative to the NucML result. The higher fitted score establishes the example of a search miss. The reported uncertainty concerns evidence for the biological comparison. The underlying study sequenced the complete 1,047-base gene. MOLPHY used 1,044 aligned positions in its reanalysis. [MOLPHY 2.3, pp. 122 and 126–130](https://stat.sys.i.kyoto-u.ac.jp/titech/class/doc/csm96.pdf), [Kocher et al. 1995](https://doi.org/10.1006/mpev.1995.1039).

## Published implementations

- **Both proposals in the original software setting.** Katoh and Miyata generate bootstrap-NJ starts from MOLPHY maximum-likelihood distances and search each start with tree bisection and reconnection (TBR). Their algorithm enumerates TBR candidates, optionally ranks them by approximate JTT likelihood using ProtML 2.3 and retains the top 40% for full likelihood optimization, then repeats improving moves. They skipped the ranking filter in their small SOX example and applied full likelihood optimization to all generated candidates. They report the same best observed tree from 100 NJ starts (including the original-alignment NJ start) and 100 random starts. Figure 2 compares the terminal score distributions with ordinary ProtML NNI. The bootstrap replicates generate starting trees for the search on the observed alignment. [Katoh and Miyata 1999, Methods and Fig. 2, pp. 130–131](https://doi.org/10.1016/S0014-5793(99)01621-X).
- **Broader moves under the original nucleotide model family.** Hordijk and Gascuel implement subtree pruning and regrafting (SPR) using a distance-based screen, local partial-likelihood updates, and successively more thorough branch reoptimization for shortlisted moves. Their combined PhyML+SPR algorithm calls SPR when NNI stalls and resumes NNI after an improvement. Section 6 uses HKY, estimates the transition/transversion parameter during the search, and compares 10 random and 10 parsimony starts on seven empirical alignments. The distance criterion screens candidates and the final decisions use likelihood, so this is an extension of the likelihood search even when a distance tree supplies the start. [Hordijk and Gascuel 2005, §§4–6 and Tables 1–4](https://doi.org/10.1093/bioinformatics/bti713).
- **A best-of-searches option.** PhyML 3.0 uses a parsimony filter for SPR. Its BEST option returns the higher-scoring result of NNI and SPR, and RAND adds SPR runs from random starts to the comparison. Selecting the best common-model score preserves the best result among the included searches. The paper reports that the NNI result can sometimes be better than the single SPR result, so running both has a purpose even with the larger SPR neighborhood. [Guindon et al. 2010, SPR, BEST and RAND, p. 310](https://doi.org/10.1093/sysbio/syq010).
- **Measured benefit of repeated searches.** Liu et al. compare independent search counts on 19,414 single-gene alignments from 15 studies with IQ-TREE and RAxML-NG. Figure 2 compares recovery of each program's best observed tree among up to 100 runs. More runs often recover a better result, with strongly dataset-dependent returns. The reference is the highest score those 100 searches found. [Liu et al. 2024, Fig. 2 and Results](https://doi.org/10.1093/sysbio/syae031).

These papers implement and test the remedies the question proposes. The SOX and later nucleotide benchmarks are on separate alignments from the reported cichlid example. Their search scores are empirical best-found values. The result concerns practical escape from one-step local searches, with exact global maximization a separate problem.

Exact and semantic searches of the catalogue and all pull-request states found no existing result for this question. The related Hordijk catalogue questions concern further tuning and implementation of the 2005 SPR filters. The published algorithms and results are credited to the cited authors. The-Anh Vu-Le directed the catalogue research, and OpenAI Codex checked the source correspondence.
