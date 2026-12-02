# DIAMOND as a faster SIMD protein search

Rognes (2001), Discussion, p. 1652, asks whether another SIMD search algorithm can reach NCBI BLAST v2 sensitivity with substantially higher speed. This is a practical comparison of protein search methods. The Results section, Table 1 and Figs. 3–4, identifies BLAST v2.0.14 as the comparator. The paper measures the fraction of known homologous protein-domain pairs found at a given false-positive rate in the PDB40D-B all-against-all SCOP benchmark. It measures time separately with 11 protein queries against SWISS-PROT release 39 using BLOSUM62 and affine gap cost $11+k$ for a gap of length $k$. BLAST v2 was twice as fast as ParAlign in that timing test. [Rognes 2001](https://doi.org/10.1093/nar/29.7.1647)

## Published answer

Buchfink, Reuter and Drost (2021), Fig. 1 and Methods, compare DIAMOND v2.0.7 with BLASTP v2.10.0. The input is 1.71 million SCOPe-annotated protein queries selected from October 2019 NCBI nr by superfamily. The targets are 7.74 million SCOPe-annotated sequences from the September 2019 UniRef50 release. Both sets were shuffled in local windows outside their annotated ranges. The AUC1 for a query is the fraction of reference members of its annotated protein family reached before the first hit to a different SCOPe fold. The benchmark averages coverage across query domains and across queries. Its ROC curves show family coverage against errors per query. [Published benchmark, Fig. 1 and Main benchmark](https://doi.org/10.1038/s41592-021-01101-x)

| Program and mode | Mean AUC1 | Runtime, seconds | Speedup over BLASTP |
| --- | ---: | ---: | ---: |
| BLASTP v2.10.0 | 0.622 | 4,055,210 estimated | 1× |
| DIAMOND v2.0.7 default | 0.249 | 508 | 7,983× |
| DIAMOND v2.0.7 sensitive | 0.543 | 3,064 | 1,324× |
| DIAMOND v2.0.7 very-sensitive | 0.601 | 11,257 | 360× |
| DIAMOND v2.0.7 ultra-sensitive | 0.623 | 49,469 | 82× |

The numbers are from cells A2:I6 of the journal’s Fig. 1a workbook tab. The paper rounds 82-fold to about 80-fold. The full BLASTP sensitivity run used the Draco cluster. Its full-run workstation time was estimated from a random 10,000-query subset. The article’s Methods name a Threadripper 2970WX workstation, while the supplement’s Environment section names a 3960X. Both specify 24 cores and 256 GB RAM. The timings above are the source workbook’s reported comparison. [Figure 1 source workbook](https://media.springernature.com/full/springer-static/esm/art%3A10.1038%2Fs41592-021-01101-x/MediaObjects/41592_2021_1101_MOESM3_ESM.xlsx) · [Supplement, Environment and Programs](https://media.springernature.com/full/springer-static/esm/art%3A10.1038%2Fs41592-021-01101-x/MediaObjects/41592_2021_1101_MOESM1_ESM.pdf)

Figure 1b shows comparable or slightly better coverage at low error rates for the very-sensitive and ultra-sensitive modes. BLASTP gains a small advantage above one mean false positive per query. The ultra-sensitive mode is the direct match for the overall AUC1 criterion. The comparison advances the original empirical objective on a modern protein-to-protein benchmark with a related structural ground truth. It uses a different workload and baseline version from the 2001 paper. [Figure 1](https://doi.org/10.1038/s41592-021-01101-x)

## SIMD and prior work

DIAMOND double-indexes spaced seeds. Its Methods describe an SSE Hamming filter, AVX2 ungapped extension across up to 32 subject sequences, and SIMD banded Smith–Waterman extensions adapted from inter-sequence SWIPE. The algorithm answering this question is the measured whole search workflow. The supplement records native compilation, `STRICT_BAND=OFF`, and the settings used for each mode. [Methods](https://doi.org/10.1038/s41592-021-01101-x) · [Pinned code archive](https://doi.org/10.6084/m9.figshare.14071334.v1)

Rognes’s earlier SWIPE (2011), Methods Table 1 and Discussion, is the inter-sequence SIMD antecedent. The benchmarked SWIPE 1.0 computed exact Smith–Waterman scores for BLAST v2.2.24 and BLAST+ v2.2.24+ runtime comparisons. Its quoted speed advantage was roughly twofold with BLOSUM50, while BLAST was roughly twice as fast with BLOSUM62. The prototype benchmark did not measure a structural homology sensitivity curve, and the paper describes alignment reporting and statistical significance as future work. This makes SWIPE pertinent to the SIMD implementation, with the matched sensitivity and runtime evidence supplied by DIAMOND. [Rognes 2011](https://doi.org/10.1186/1471-2105-12-221)

The catalogue, historical PR map, and all open and closed PRs were searched by question ID and algorithm names. PR #342 already noted DIAMOND when screening a different question. This record adds the published relationship for `paralign.5`, with the actual benchmark modes and runtime denominator. The published results are by the cited authors. OpenAI Codex assisted with comparing the source and the publication data. [Earlier source audit, PR #342](https://github.com/vltanh/phylogenetics-open-questions/pull/342)
