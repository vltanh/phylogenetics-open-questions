# DIAMOND as a faster SIMD protein search

Rognes (2001), Discussion, p. 1652, asks whether another SIMD search algorithm can reach NCBI BLAST v2 sensitivity with substantially higher speed. Table 1 identifies BLAST v2.0.14 as the gapped NCBI comparator. The paper measures the fraction of known homologous protein-domain pairs found at a given false-positive rate in the PDB40D-B all-against-all SCOP benchmark. It measures time separately with 11 protein queries against SWISS-PROT release 39 using BLOSUM62 and affine gap cost $11+k$ for a gap of length $k$. BLAST v2 was twice as fast as ParAlign in that timing test. [Rognes 2001](https://doi.org/10.1093/nar/29.7.1647)

## SCOPe benchmark

Buchfink, Reuter and Drost (2021), Fig. 1 and Methods, compare DIAMOND v2.0.7 with BLASTP v2.10.0. The input is 1.71 million SCOPe-annotated protein queries selected from October 2019 NCBI nr by superfamily. The targets are 7.74 million SCOPe-annotated sequences from the September 2019 UniRef50 release. Both sets were shuffled in local windows outside their annotated ranges. The AUC1 for a query is the fraction of reference members of its annotated protein family reached before the first hit to a different SCOPe fold. The benchmark averages coverage across query domains and across queries. Its ROC curves show family coverage against errors per query. [Published benchmark, Fig. 1 and Main benchmark](https://doi.org/10.1038/s41592-021-01101-x)

| Program and mode | Mean AUC1 | Runtime, seconds | Speedup over BLASTP |
| --- | ---: | ---: | ---: |
| BLASTP v2.10.0 | 0.622 | 4,055,210 estimated | 1× |
| DIAMOND v2.0.7 default | 0.249 | 508 | 7,983× |
| DIAMOND v2.0.7 sensitive | 0.543 | 3,064 | 1,324× |
| DIAMOND v2.0.7 very-sensitive | 0.601 | 11,257 | 360× |
| DIAMOND v2.0.7 ultra-sensitive | 0.623 | 49,469 | 82× |

The numbers are from cells A2:I6 of the journal’s Fig. 1a workbook tab. Dividing the estimated BLASTP time by the measured ultra-sensitive DIAMOND time gives $4{,}055{,}210 / 49{,}469 \approx 81.97$. The full BLASTP sensitivity run used the Draco cluster. Its full-run workstation time was estimated from a random 10,000-query subset. The article’s Methods name a Threadripper 2970WX workstation, while the supplement’s Environment section names a 3960X. Both specify 24 cores and 256 GB RAM. [Figure 1 source workbook](https://media.springernature.com/full/springer-static/esm/art%3A10.1038%2Fs41592-021-01101-x/MediaObjects/41592_2021_1101_MOESM3_ESM.xlsx), [Supplement, Environment and Programs](https://media.springernature.com/full/springer-static/esm/art%3A10.1038%2Fs41592-021-01101-x/MediaObjects/41592_2021_1101_MOESM1_ESM.pdf)

Figure 1b shows that the very-sensitive and ultra-sensitive modes attain comparable or higher coverage in the low-error range. BLASTP can attain higher coverage in parts of the higher-error range. The ultra-sensitive mode comes closest to BLASTP’s mean AUC1. The comparison uses a structural ground truth on a workload and BLASTP version different from those in Rognes’s experiment. [Figure 1](https://doi.org/10.1038/s41592-021-01101-x)

## SIMD and prior work

DIAMOND double-indexes spaced seeds. Its Methods describe an SSE Hamming filter, AVX2 ungapped extension across up to 32 subject sequences, and SIMD banded Smith–Waterman extensions adapted from inter-sequence SWIPE. The benchmark measures the search workflow as a whole. The supplement records native compilation and `STRICT_BAND=OFF`, under which reported results can vary slightly by instruction set. [Methods](https://doi.org/10.1038/s41592-021-01101-x), [Pinned code archive](https://doi.org/10.6084/m9.figshare.14071334.v1)

Rognes’s SWIPE (2011), Methods Table 1 and Discussion, is the inter-sequence SIMD antecedent. In the paper’s runtime comparisons with BLAST v2.2.24 and BLAST+ v2.2.24+, SWIPE 1.0 computed exact Smith–Waterman scores. Its quoted speed advantage was roughly twofold with BLOSUM50, while BLAST was roughly twice as fast with BLOSUM62. The prototype benchmark did not measure a structural homology sensitivity curve, and the paper describes alignment reporting and statistical significance as future work. DIAMOND uses the inter-sequence strategy in its gapped extensions. [Rognes 2011](https://doi.org/10.1186/1471-2105-12-221)
