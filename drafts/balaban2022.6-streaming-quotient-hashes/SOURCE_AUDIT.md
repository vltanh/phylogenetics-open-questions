# Source, repository and selection audit

Audit date: November 29, 2026 (America/Chicago). This records a targeted literature and repository search, not a guarantee of exhaustive novelty.

## Selected question and faithful objective

`balaban2022.6`, *Genome-wide alignment-free phylogenetic distance estimation under a no strand-bias model*, Balaban, Bristy, Faisal, Bayzid and Mirarab (2022), [DOI 10.1093/bioadv/vbac055](https://doi.org/10.1093/bioadv/vbac055); [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC9383262/).

Section 4 explicitly proposes computing the four Jaccards without replacing input letters. Section 2.5 specifies adding the reverse complement first, then replacing A→C, A→G, A→T and C→G. Those are precisely the four maps implemented and formalized here. The section also mentions sketching and compressed sets as separate directions. This package answers the exact computational question and does not pretend to settle statistical sketch calibration or downstream model adequacy.

The official repository [nishatbristy007/NSB](https://github.com/nishatbristy007/NSB) was inspected at immutable commit `6e284f897cf48ce3f8abe0729efd3f74bd675489`. In `jaccard_estimator_jf_free.py`, `saveEncoding2` builds the original array, `replaceEncoding` loads that array and computes `np.unique(func(set1, k, mask))`, and `saveReplacedEncoding` writes the replaced arrays. The four replacement functions operate on stored bit encodings. The new program instead computes the four quotient encodings during the input scan. We did not copy upstream code into this package or run its whole dependency stack.

## Prior techniques and novelty boundary

- [Steinegger and Söding (2018), *Clustering huge protein sequence sets in linear time*](https://doi.org/10.1038/s41467-018-04964-5), uses reduced-alphabet word hashing. Alphabet reduction and hashing are not new.
- [Baker and Langmead (2023), *Genomic sketching with multiplicities and locality-sensitive hashing using Dashing 2*](https://genome.cshlp.org/content/33/7/1218), supports reduced protein alphabets. This is also clear prior art against any claim to invent reduced-alphabet sketching.
- [Broder (1997)](https://doi.org/10.1109/SEQUEN.1997.666900) establishes resemblance/containment hashing; [Mash (Ondov et al., 2016)](https://doi.org/10.1186/s13059-016-0997-x) applies MinHash in genomics. The present exact method needs neither a random-hash model nor a concentration theorem.
- Searches for NSB with “hash functions”, “replacing letters”, “four Jaccard”, “replacement quotient k-mer hashing”, and “reduced alphabet MinHash DNA” found the original NSB question, its dissertation version, and these general techniques. No later primary source was found giving this particular one-pass, exact, two-strand NSB construction. This is a limited literature finding, not an assertion that the elementary component lemmas are publishably novel.

The claimed result is an explicit algorithmic completion of this source question with complete set semantics. The source paper already anticipated the general strategy. A performance comparison on full genome workloads and integration with the full correction pipeline are further engineering work, not established results in this package.

## Repository exclusion audit

The root audit used base commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, fetched 311 remote branch heads and searched all-history filenames and commit messages for the alignment-free placement family identifiers. Specific all-state PR searches for `balaban2022` found no result. The selected directory was absent from the base tree. Existing branches and PRs for related MISA placement work were excluded rather than repackaged. A shared machine-readable root audit may accompany this file in `checks/`.

## Older Skmer candidates screened before the 2022 question

| Catalogue question | Primary evidence and selection decision |
| --- | --- |
| `skmer.1` (2019), placing a genome skim on a reference phylogeny | **Answered in literature:** [APPLES, Balaban et al. (2020), DOI 10.1093/sysbio/syz063](https://doi.org/10.1093/sysbio/syz063), explicitly accepts assembly-free Skmer distances and evaluates placement of real genome skims. Its [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7164367/) describes both the algorithm and biological tests. No new result claimed. |
| `skmer.3` (2019), information-theoretic minimum coverage | The original [Skmer paper](https://doi.org/10.1186/s13059-019-1632-4) calls for bounds, but a general near-optimal theory was not found in this search. Simple independent-locus Bernoulli bounds would assume away the unordered-read and repeat issues. [Fan, Legried and Roch, *An impossibility result for phylogeny reconstruction from k-mer counts*](https://arxiv.org/abs/2010.14460), shows why fixed-k large-sequence consistency cannot be assumed. No source-faithful new coverage theorem established; deferred. |
| `skmer.4` (2019), contaminant reads without known contaminant sources | [CONSULT (2021), DOI 10.1093/nargab/lqab071](https://doi.org/10.1093/nargab/lqab071), improves matching and removal while still using reference libraries. Entirely source-free separation requires extra identifiability assumptions; a generic mixture ambiguity would be too weak a substitute for the intended method. Deferred without a new result. |
| `skmer.5` (2019), multi-taxon genome-skimming samples | **Partly answered in literature:** [MISA, Balaban and Mirarab (2020), DOI 10.1093/bioinformatics/btaa489](https://doi.org/10.1093/bioinformatics/btaa489), provides a model and numerical optimization for phylogenetic double placement. It does not settle arbitrary mixtures. Repository PR [#165](https://github.com/vltanh/phylogenetics-open-questions/pull/165) already tackles a related MISA identification question; excluded to avoid repeating work. No general exact mixture decomposition obtained here. |
| `skmer.8` (2019), structural variation and the meaning of distance | The catalogue already cites [ReSkmer (2026), DOI 10.1186/s13059-026-04108-9](https://doi.org/10.1186/s13059-026-04108-9), and rate-estimation work with small indels. [DipSkmer (2026)](https://doi.org/10.1371/journal.pcbi.1014823) additionally handles diploid-population effects. Arbitrary duplications/losses remain beyond those models. Repackaging classical repeated-word ambiguity would not settle the authors' intended modelling problem; deferred. |

The literature search used two search engines, original journal articles, authors' full text and official source repositories. No review or secondary summary is treated as a new theorem. The order of work therefore respected the older 2019 questions before selecting the more concrete, unworked 2022 computational question.
