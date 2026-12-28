# Research and prior-work audit

Audit date: **2026-11-29** (user's America/Chicago date).

## Selection and repository exclusion check

The catalogue's Alignment quality family has 45 theoretical entries. The task explicitly requests untouched questions and requires recording answers already available in literature. Initial candidates `ahola2006.2` and `dress2008.4` were excluded because they already have repository PRs (#110 and #106 respectively).

For this question, searches covered the main-tree snapshot at commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, `drafts.tsv`, and the coordinating agent's all-state snapshot of **286 pull requests**. Searches for `misof2009`, `ALISCORE`, and the relevant gap-ambiguity vocabulary found no previous package or matching PR. This is a dated repository snapshot, not a guarantee about future or concurrent unpublished work.

## Why misof2009.5 is literature-resolved

The original question is transcribed in `questions.tsv` from the Drawbacks discussion, p. 32 of Misof and Misof (2009): develop hypothesis-driven detection of random similarity between two internally aligned sequence groups. The original paper's bibliographic record and abstract were checked; the full original p. 32 was not independently available in this audit. The later implementation evidence is direct:

| Primary source | Inspected location | Relevant evidence |
| --- | --- | --- |
| [Official ALISCORE manual](https://bonn.leibniz-lib.de/dateien/atoms/files/aliscore_v.2.0_manual_0.pdf) | v2.0; §2.8, p. 6 | `-o` selects a specified taxon group against its complement and omits same-group comparisons. |
| Same manual | §3.6, p. 8 | The pair list is explicitly built from the cross-group comparisons. |
| Same manual | §3.8, p. 9 | Sitewise consensus is a median of pair-profile scores. |
| Same manual | License/version, pp. 9–10 | Version 2.0, last update 22 February 2012. The search engine's later PDF crawl/upload date is not treated as the software date. |
| [Kück et al., AliGROOVE (2014)](https://link.springer.com/article/10.1186/1471-2105-15-294) | Algorithm, equations (1)–(2) | Pairwise profile scores are averaged across a specified terminal or internal split; subsets with randomized similarity are assessed. |
| Same article | Paragraph after equation (2) | Dependence among comparisons sharing related taxa is explicitly noted. |

A [third-party archived copy of the authored `Aliscore.02.2.pl`](https://github.com/chrishah/phylog/blob/master/scripts-external/Aliscore.02.2.pl) was also inspected. The header dates the script to 20 February 2012, and its median calculation uses the ordinary odd middle element/even middle-two average. It corroborates the tie convention; it does not replace the official manual as primary evidence for the existing feature.

The original **implementation/design request** is answered by the documented option. The source does not supply a universal test for the true alignment, and this package does not reinterpret the catalogue question as such a theorem. No claim is made that the reference utility reproduces the complete Monte Carlo scorer, invariant-site treatment, gap semantics, or all preprocessing of either original program.

## Neighboring questions screened and set aside

### misof2009.6 — repeat-gap ambiguity

[Assmus et al. (2013), *Equivalent Indels – Ambiguous Functional Classes and Redundancy in Databases*](https://doi.org/10.1371/journal.pone.0062803) proves a contiguous equivalence interval for a single fixed-length indel and gives an exact algorithm. Its [PubMed record](https://pubmed.ncbi.nlm.nih.gov/23658777/) and indexed primary full text were checked. [UPS-indel (2017)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5658412/) and the [SEISMIC-RNA authors' ambiguous-indel documentation](https://rouskinlab.github.io/seismic-rna/algos/ambindel.html) offer further practical algorithms. Thus elementary single-gap repeat sliding is not a fresh open problem. Equivalence of observed edited strings does not identify which evolutionary deletion actually occurred, and the single-indel theorem does not by itself settle arbitrary coupled multi-gap MSA histories. No new question directory or novelty claim was created for this screened direction.

### misof2009.4 — redundant sequences and clustering

The official ALISCORE manual §3.4 already removes identical or compatible subset sequences, and §2.5 describes tree-based consensus comparisons. These observations establish prior partial implementation, not an exact solution for maximally divergent clustering of nearly equal sequences. The present inverse multiplicity identity is restricted to declared **exact score classes** and should not be substituted for that broader clustering request.

## Novelty and stopped directions

- Cross-block selection, use of pair profiles, and the original mean/median diagnostics are prior work.
- The mathematical statements in this package are elementary explanatory characterizations and formal targets. No theorem-priority or publication-novelty claim is made.
- No empirical validation of new biological performance was attempted because this is a literature-resolution and deterministic aggregation audit.
- Statistical calibration, unknown true homology, near-duplicate clustering, and arbitrary coupled indel histories remain outside the package. The throughput choice was to document the resolved implementation question rather than relabel these broader problems as solved.
