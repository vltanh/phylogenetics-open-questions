# Source and prior-work audit

Audit date: 2026-11-29. Question: `psar.4`, Alignment quality, Kim–Ma (2011).

## Repository exclusion audit

Before work, the current repository and all 286 captured PR titles/bodies were searched. Direct GitHub searches for `psar` and `zorro` returned no PR matches. The selected question had no prior research directory in the checked main snapshot `0960bcc7ac47dc7e28b8be676aaefecac5665507`; `questions.tsv` itself is the source catalogue, not previous work on a solution. The coordinating agent also performed a repository-wide all-history audit.

`misfits.1` was discarded after discovery of PR [#122](https://github.com/vltanh/phylogenetics-open-questions/pull/122), which already contains all-root optimization and common-root characterizations. No MISFITS result is claimed here.

## Primary literature examined

1. Kim and Ma, **PSAR: measuring multiple sequence alignment reliability by probabilistic sampling**, NAR 39 (2011), 6359–6368, [doi:10.1093/nar/gkr334](https://doi.org/10.1093/nar/gkr334). Methods: independent contexts and collection of only distinct sampled alignments. Discussion: probability-weighted pair score proposed as future work. This is the exact `psar.4` source.
2. Kim and Ma, **PSAR-Align: improving multiple sequence alignment using probabilistic sampling**, Bioinformatics 30 (2014), 1010–1012, [doi:10.1093/bioinformatics/btt636](https://doi.org/10.1093/bioinformatics/btt636). Later use of sampled alignments for expected-accuracy realignment; establishes relevant subsequent work, but not the finite distinct-ensemble inclusion correction analyzed here.
3. Horvitz and Thompson, **A generalization of sampling without replacement from a finite universe**, JASA 47 (1952), 663–685, [doi:10.1080/01621459.1952.10483446](https://doi.org/10.1080/01621459.1952.10483446). The general correction by inclusion probability is already known. The paper does not claim to invent it.
4. Wu, Chatterji and Eisen, **Accounting For Alignment Uncertainty in Phylogenomics**, PLOS ONE 7 (2012), e30288, [doi:10.1371/journal.pone.0030288](https://doi.org/10.1371/journal.pone.0030288). Distinguishes posterior pair scoring from column aggregation; asks for retention of locally reliable subgroups.
5. Ali, Bogusz and Whelan, **Identifying Clusters of High Confidence Homologies in Multiple Sequence Alignments**, MBE 36 (2019), 2340–2351, [doi:10.1093/molbev/msz142](https://doi.org/10.1093/molbev/msz142). **Divvier answers the practical direction of `zorro.1` in the literature** by clustering supported homologies inside each column and keeping partial columns or separate cluster columns. It does not supply a universal guarantee that filtering improves tree inference. Therefore `zorro.1` was not selected as a new unsolved method-development target.

## Released PSAR source audit

The author's [software page](https://www.jkimlab.org/software.html) links [ma-compbio/PSAR](https://github.com/ma-compbio/PSAR). Inspected revision:

`5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e`.

- [`psar.cpp`](https://github.com/ma-compbio/PSAR/blob/5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e/psar.cpp), blob `07e6cd0a932690f9e116ecfab7c252e72c34cbfa`: each context uses original input rows; gapless targets are skipped; gap size controls sampling count; a map keyed by the complete alignment string retains one copy. A returned score is stored only upon first insertion.
- [`scores.cpp`](https://github.com/ma-compbio/PSAR/blob/5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e/scores.cpp), blob `a5cb98b25ff17e8b4fd6a313362700abc73b9ade`: reads alignment files, counts retained original residue pairs, divides by the number of files; stored originating-context scores are not used.
- [`model.cpp`](https://github.com/ma-compbio/PSAR/blob/5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e/model.cpp): stochastic traceback, optional deterministic threshold decisions, and returned score `lls - _logfullprob`. We do not certify that this value is the actual proposal probability under all execution modes. This audit does not modify upstream code.

The source treats the output directory as its sample inventory. The interpretation in our paper assumes a fresh output directory. We make no assertion that mathematical ideal independence exactly describes a finite pseudorandom implementation.

## Search record and novelty boundary

Queries included `MISFITS root Fitch extra substitutions`, `PSAR weighted pair score probability`, `PSAR weighted score alignment probability`, `PSAR deduplication alignment`, `PSAR distinct samples probabilities alignment`, and `ZORRO local accuracy clade`. Both search systems were used, and the original full methods and author-linked source were checked.

No matching PSAR-specific finite-design correction or all-budget support-loss statement was located in this search. This is a documented search result, not exhaustive novelty certification. The general sampling identity is known; the proposed contribution is a precise source-facing formulation, finite impossibility statement, and reviewable implementation. We therefore retain **Partial**, and do not change the catalogue to solved.
