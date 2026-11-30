# Literature and repository audit

Audit date: **2026-11-29**. Target: `witch-ng.2`, Scalable alignment. This audit distinguishes a useful unresolved specialization from already published exact HMM search.

## Original question and implementation

**Baqiao Liu and Tandy Warnow (2023), WITCH-NG: Efficient and Accurate Alignment of Datasets with Sequence Length Heterogeneity.** [DOI](https://doi.org/10.1093/bioadv/vbad024), [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC10035637/). Section 7 suggests reducing query–HMM comparisons, including through UPP2. The retained models contribute to a consensus alignment. This package addresses selection correctness and a restricted exact scorer; it does not claim the requested end-to-end speed evaluation is complete.

Official implementation, pinned to revision
`301643d86d5eca66d294ac8a2dc2dd119fa3ef42`:

- [`score_calc.rs`](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/score_calc.rs): adjusted mass is `n_h * 2^b_h`, with a common ensemble normalization, followed by selection of ten models.
- [`adder.rs`](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/adder.rs): a supported alignment pair gets the selected model's normalized weight times the nongap count of the corresponding subset column.
- [`external.rs`](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/external.rs): calls `hmmsearch --max --noali -E 999999999`; parsing uses the final sequence bit score.

The common denominator is unnecessary for the exact ranking and consensus argmax once correct top-k membership is known. The size factor and column multiplicity are retained in our statements and checks.

**UPP2 (Park et al., 2023).** [DOI](https://doi.org/10.1093/bioinformatics/btad007), [publisher article](https://academic.oup.com/bioinformatics/article/39/1/btad007/6982552). Hierarchical search scores the two children, descends through the higher-scoring one, and retains the best encountered model. EarlyStop can terminate when both children fall below the incumbent. Our recursive traces reproduce these decision rules, with a deterministic left tie convention. The counterexamples have a strict wrong first decision, so that convention does not cause the failure. The profiles are built on nested subsets; we do not claim that a particular inferred guide tree or default HMMER training necessarily generates these profiles.

## Exact HMM model search is already in the literature

**Yasuhiro Fujiwara, Yasushi Sakurai and Masashi Yamamuro (2008), SPIRAL: Efficient and Exact Model Identification for Hidden Markov Models.** KDD 2008, 247–255. [DOI](https://doi.org/10.1145/1401890.1401924).

**Yasuhiro Fujiwara, Yasushi Sakurai and Masaru Kitsuregawa (2009), Fast Likelihood Search for Hidden Markov Models.** ACM Transactions on Knowledge Discovery from Data. [Extended author manuscript](https://www.tkl.iis.u-tokyo.ac.jp/new/uploads/publication_file/file/342/Fujiwara_TKDD200909.pdf). The [author-institution publication record](https://www.kecl.ntt.co.jp/icl/ls/publication-2009.html) confirms November 2009 publication; the manuscript itself has placeholder volume fields.

The primary extended paper explicitly seeks the model with the highest-probability state path. It uses optimistic likelihood estimates, state clustering and successive refinement for exact search, and discusses highest-k model queries. Consequently neither exact HMM search, optimistic pruning, nor a generic top-k extension is new here. Our positive certificate applies to finite **Forward sums** through coefficientwise envelopes; it is included as a transparent sufficient condition and executable prototype, not as a claim to have invented certified model search.

**Simon Carter, Marc Dymetman and Guillaume Bouchard (2012), Exact Sampling and Decoding in High-Order Hidden Markov Models.** [ACL Anthology](https://aclanthology.org/D12-1103/). Optimistic lower-order approximations with refinement also have substantial precedent in exact inference. This further limits any generic algorithmic novelty claim.

## Later alignment acceleration

**Kayvon Mazooji and Ilan Shomorony (2024), Fast multiple sequence alignment via multi-armed bandits.** [DOI](https://doi.org/10.1093/bioinformatics/btae225), [open text](https://pmc.ncbi.nlm.nih.gov/articles/PMC11211838/). BanditUPP adapts comparisons using a k-mer-based proxy. Its selection guarantee concerns that proxy; it does not provide the missing certificate for the exact final HMMER ranking used by WITCH-NG. It is relevant progress on the original speed goal and should be compared in any future benchmark.

## Why the production scorer remains a real boundary

**Sean R. Eddy (2011), Accelerated Profile HMM Searches.** [DOI](https://doi.org/10.1371/journal.pcbi.1002195), [open text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3197634/).

The [official HMMER guide](https://eddylab.org/software/hmmer/CURRENT/Userguide.pdf) and [`src/p7_pipeline.c`](https://github.com/EddyRivasLab/hmmer/blob/9acd8b6758a0ca5d21db6d167e0277484341929b/src/p7_pipeline.c) show that the final sequence bit score is not simply an uncorrected Forward log-likelihood. The pipeline applies composition-related correction and can replace a whole-sequence score with a domain-reconstruction score. The pipeline source is pinned to revision `9acd8b6758a0ca5d21db6d167e0277484341929b`. An upper bound on raw Forward mass is therefore insufficient without a separate domination argument for the final reported score. No such domination argument is asserted here.

## Repository duplicate search

The root audit used main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, inspected 309 origin remote refs using tree names and commit messages, and searched titles/bodies of 286 all-state pull requests. No prior `witch-ng.2` directory, branch or pull-request work was found in that snapshot. A refresh before pushing is recorded by the coordinating agent. Searches included the exact question ID, WITCH/UPP2/HMM-selection variants, source paper titles and the candidate mathematical description.

This is a search record, not a proof that the counterexample has never appeared anywhere. The strongest defensible novelty claim is that the explicit positive-emission, nested-trained, fixed-k failure family was not found in the audited repository or consulted primary literature.

## Earlier candidates excluded or deferred

| Candidate | Reason |
| --- | --- |
| `sate-ii.1` | Prior repository work, PR #17; excluded. |
| `papara.3` | Prior repository work, PR #115; excluded. |
| `papara.4` | The gap-model direction is addressed by PaPaRa 2.0, Section 2.1, [technical report](https://cme.h-its.org/exelixis/pubs/Exelixis-RRDR-2012-5.pdf). |
| `papara.2` | Candidate screening was already studied in Wegmann's 2019 [PaPaRa optimization thesis](https://cme.h-its.org/exelixis/pubs/masterJohanna.pdf). No sufficiently strong new completion established in the audit. |
| `blackshields2010.1` | A generic landmark/metric-dimension reformulation would overlap known finite-ultrametric results; a useful seed-selection theorem tied to mBed remained unestablished. |
| `katoh2012.1` | Substantial later constrained-addition work exists, including [EMMA](https://pmc.ncbi.nlm.nih.gov/articles/PMC10704716/); no strong untouched completion established within this pass. |

## Search scope

Searches covered the exact WITCH-NG question wording, WITCH-NG/UPP2 selection and top-k variants, later alignment acceleration, exact HMM model search, hierarchical HMM upper bounds, Forward/Viterbi model pruning, default HMMER score semantics and the cited papers' primary references. The SPIRAL finding changed the framing: the package leads with a concrete counterexample and marks the certificate as a known-method specialization.
