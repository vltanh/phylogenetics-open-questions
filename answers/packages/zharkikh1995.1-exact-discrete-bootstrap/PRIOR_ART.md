# Prior-art and repository audit

Audit date: 29 November 2026. Selected question: `zharkikh1995.1`. Status: **Partial**.

## Repository search

The initial repository head was `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The audit searched the working tree, history/ref content, and 309 fetched remote refs, excluding the catalogue rows themselves. The pattern set included the exact question ID, `felsenstein1985.[123]`, complete-and-partial bootstrap, and delete-half wording. There were zero noncatalogue content matches for this selected family. The parent session's full inventory of 286 PRs was also searched, including PR titles/bodies and available changed-file information. No prior approach to `zharkikh1995.1` was identified. Branch names and metadata were checked as well.

This scope includes fetched branches and PRs visible in the audit; it cannot certify the absence of deleted, private, inaccessible, or unindexed work. No shared catalogue or prior result directory was modified.

## Sources and conclusions

1. **Zharkikh and Li (1995), original question.** *Estimation of Confidence in Phylogeny: The Complete-and-Partial Bootstrap Technique*, Molecular Phylogenetics and Evolution 4, 44–63. [DOI](https://doi.org/10.1006/mpev.1995.1005); [PubMed abstract](https://pubmed.ncbi.nlm.nih.gov/7620635/). The abstract and catalogue question were inspected. Access to the publisher's full article failed; a complete reading of that article is not claimed.
2. **Li and Zharkikh (1995), primary review by the same authors.** *Statistical Tests of DNA Phylogenies*, Systematic Biology 44, 49–63. [DOI](https://doi.org/10.1093/sysbio/44.1.49); [primary PDF mirror](https://citeseerx.ist.psu.edu/document?doi=a0db5fac6fd53e32288c3b5a95b8dd479f431447&repid=rep1&type=pdf). The discussion on pages 60–61 distinguishes conditional support from unconditional confidence, discusses a normal-approximation discreteness correction at larger sample sizes, and explains the limitations of the simplified multinomial model for actual reconstruction methods. This motivates, but does not validate, the present narrower model.
3. **Efron, Halloran and Holmes (1996).** *Bootstrap confidence levels for phylogenetic trees*, PNAS 93, 7085–7090. [DOI](https://doi.org/10.1073/pnas.93.14.7085); [author-hosted PDF](https://pages.stat.wisc.edu/~larget/phylogeny/efron-halloran-holmes-PNAS-1996.pdf). Confidence calibration and ordinary bootstrap probabilities are distinct. The present exact conditional routine is not a replacement for that inferential theory.
4. **Hill (1973).** *Diversity and Evenness: A Unifying Notation and Its Consequences*, Ecology 54, 427–432. [DOI](https://doi.org/10.2307/1934352). The effective count recovered here is the established order-two Hill/reciprocal-Simpson diversity of normalized rival probabilities. This interpretation is credited rather than claimed as a new index.
5. **Already addressed nearby question: `felsenstein1985.3`.** Delete-half jackknife methods were discussed and implemented long before this audit. [Felsenstein (1985)](https://doi.org/10.1111/j.1558-5646.1985.tb00420.x), [Farris et al. (1996), *Parsimony Jackknifing Outperforms Neighbor-Joining*](https://doi.org/10.1111/j.1096-0031.1996.tb00196.x), and [PHYLIP Seqboot documentation](https://csbf.stanford.edu/phylip/seqboot.html) document the earlier development. That question was not selected as an untouched discovery.

## Search strategy

Queries combined the original title/authors with “discreteness,” “exact multinomial,” “small sample,” “complete partial bootstrap correction,” “plurality probability,” “multinomial mode,” “ties,” and “two scale identifiability.” Separate searches covered exact count-vector algorithms, reciprocal-Simpson diversity, and the older jackknife candidates. Primary papers, original author documentation, and the authors' review were preferred. The original article's full-text access failure remains a material limit to priority assessment.

No located source was found to state exactly the full collection of the finite conditional algorithm, `B3/B4` identities, equal-rival inversion, and explicit positive collision presented here. This is a bounded search outcome, not proof that every individual identity is new. Occupancy generating functions and low-order symmetric identities are standard and readily rediscoverable. Existing exact multinomial inference should not be described as solved for the first time by this note.

## Decision and unresolved work

The repository question is not marked solved. This draft removes the normal approximation from a clearly stated conditional calculation and exposes what a particular two-scale inversion identifies. It does not prove confidence calibration, unbiasedness, a general reduction from parsimony or neighbor joining, or correction for all factors mentioned in the original question. Those remaining requirements are recorded in the paper and PR summary. The unformalized full-response identification checkpoint is separately labeled.
