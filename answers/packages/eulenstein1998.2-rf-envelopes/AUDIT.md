# Selection, repository, and literature audit

Audit date: **29 November 2026**, user-facing local date. Base repository snapshot:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Priority and repository exclusion

The shared selection screen read the catalogue's 229 theoretical questions in “Duplication, loss, transfer and paralogy”, all 286 then-visible PR records (including closed PRs), and top-level paths across 308 remote refs. It identified 24 already-touched question IDs. Exact ID/path searches were supplemented by inspection of related GDL PR descriptions and packages. This is a bounded, recorded screen; absence of a match is not a proof of novelty.

The long-standing 1998 questions were selected first because their precise finite-tree models admit concrete proofs and independently checkable examples. The intended outcome here is an exact comparison/characterization, rather than another broad asymptotic statement.

No directory, PR or branch addressing `eulenstein1998.2` was found in the inspected snapshot. These close-looking prior records were examined:

| Record | Actual scope; why this question is distinct |
|---|---|
| [PR 21](https://github.com/vltanh/phylogenetics-open-questions/pull/21) | GDL algorithms and statistics, including `doyon2008.2`, exact cost counts and PLR diameters. These do not establish RF-conditioned original EMV intermediate/crossing envelopes. |
| [PR 40](https://github.com/vltanh/phylogenetics-open-questions/pull/40) | Further GDL work including `doyon2008.3` and `vernot2008.2`; no solution of the present catalogue row. |
| [PR 45](https://github.com/vltanh/phylogenetics-open-questions/pull/45) | `gorecki2011.2`, `swenson2012-gene.1`, `sanchez2024.3`; the latter concerns labelled/extended labelled RF diameters, not these directed reconciliation scores at fixed ordinary rooted RF. |
| [PR 79](https://github.com/vltanh/phylogenetics-open-questions/pull/79) | `chang2013.2` joint duplication/loss score distributions over species trees. A branch named `research/gdl-loss-attribution-20261129` contained this work; its name alone would be misleading. |
| Fischer reference directory | Layout, dependency pins and Palomar conventions only; mathematical subject is unrelated. |

The working branch's initial “loss attribution” name reflects the first candidate, not a second question in this directory. Only `eulenstein1998.2` receives a research package. The catalogue TSV is not changed by this directory.

## Initial candidate answered in literature

`eulenstein1998.1` asks about enumerating losses with their corresponding duplications. The publisher abstract of Ma, Li and Zhang, *From Gene Trees to Species Trees* (2000), DOI [10.1137/S0097539798343362](https://doi.org/10.1137/S0097539798343362), explicitly states that its linear-time computation of losses associated with duplications answers the Eulenstein–Mirkin–Vingron 1998 question.

That explicit prior resolution is the reason for the pivot. It must be mentioned in the PR description. We did not obtain the full SIAM paper: the PDF endpoint returned an access error. Accordingly we do not infer an expanded-output enumeration bound beyond the abstract, or identify a new loss-attribution algorithm. The catalogue's “no paper” statement for this earlier row should be corrected after direct editorial review.

## Primary literature inspected

| Source | Access and finding | Boundary for this draft |
|---|---|---|
| Eulenstein, Mirkin, Vingron, 1997 DIMACS companion, pp. 71–94; [author manuscript](https://titan.dcs.bbk.ac.uk/~mirkin/papers/emv.pdf) | Full author PDF inspected. Defines tree clusters, LCA mapping, strict mapping intermediates, one-sided duplications and annotation losses. | Controls the literal model; intermediate nodes themselves are not individual biological losses. |
| Same authors, *Duplication-Based Measures of Difference Between Gene and Species Trees*, JCB 5:135–148 (1998), [DOI](https://doi.org/10.1089/cmb.1998.5.135), [PubMed](https://pubmed.ncbi.nlm.nih.gov/9541877/) | Catalogue's exact question and publisher/PubMed abstract inspected; full 1998 version not obtained. Identities `L=M+O` and `L=C+D` are explicitly attributed to this work. | No claim to invent these identities or to separately formalize the original crossing graphs. The full 1997 companion supplies the detailed common definitions. |
| Eulenstein–Vingron, *On the equivalence of two tree mapping measures*, DAM 88:101–126 (1998), [DOI](https://doi.org/10.1016/S0166-218X(98)00068-7) | Bibliographic/abstract-level check. | More prior mapping-equivalence work, not a new contribution here; full text unavailable. |
| Ma–Li–Zhang, SIAM J Comput 30:729–752 (2000), [publisher](https://epubs.siam.org/doi/10.1137/S0097539798343362) | Publisher abstract inspected. Explicit answer to the prior loss-attribution question. | Full text/output representation not independently checked. |
| Zhang, *From Gene Trees to Species Trees II*, TCBB 8:1685–1691 (2011), [DOI](https://doi.org/10.1109/TCBB.2011.83), [arXiv](https://arxiv.org/abs/1003.1204) | Primary abstract checked for reconciliation identities. | `DC=L−2D` and related background are prior; not a new numbered theorem of this paper. |
| Zheng–Zhang, JCB 21:578–590 (2014), [open text](https://pmc.ncbi.nlm.nih.gov/articles/PMC4116105/), [DOI](https://doi.org/10.1089/cmb.2014.0021) | Full text read, including Lemma 3 and §3.3. Common-cluster decomposition and logarithmic equivalence already established. Some online formulas are images. | The logs of costs are compared. The catalogue's “within logarithmic factors” wording is inaccurate. Their RF/D/L framework is credited; the elementary bridge for original M-additivity is explained separately in our paper. |
| Górecki–Eulenstein, *Bijective diameters of gene tree parsimony costs*, TCBB 15:1723–1727 (2018; online 2017), [DOI](https://doi.org/10.1109/TCBB.2017.2735968) | Relevant primary bibliographic/abstract record found during cross-review; full text not obtained in this package's audit. | Global bijective diameters precede this draft. The claimed addition is fixed-RF dependence and corresponding equality, not global diameter formulas. |
| Górecki–Eulenstein–Tiuryn, *The Unconstrained Diameters of the Duplication-Loss Cost and the Loss Cost*, TCBB 18:2125–2135 (2021; online 2019), [DOI](https://doi.org/10.1109/TCBB.2019.2919617), [PubMed](https://pubmed.ncbi.nlm.nih.gov/31150345/) | Primary abstract inspected; full text inaccessible. | General loss/duplication-loss diameter results exist. No global diameter novelty claim is made. |

Searches combined the question/source titles with “losses corresponding duplications”, “mapping intermediates”, “crossings”, “Robinson Foulds”, “common cluster”, “maximum”, “diameter”, “bijective”, “Sackin”, and the relevant authors. The search included both old exact identities and later metric-comparison/diameter papers. Full-text access limitations above are material to the priority assessment.

## Claimed addition and what remains unproved

The new proposed statement is the sharp **RF-conditioned** upper envelope for original intermediates and crossings, the parallel loss bound, their common complete upper equality characterization, and explicit attainability at every feasible taxon count. The elementary component upper bound itself may overlap earlier diameter work; it is re-proved on actual trees and used as a stepping stone, without claiming priority for a global diameter formula.

General decomposition is not silently assumed to be formalized. The main Lean RF theorems explicitly take an `RFDecomposition`; the paper explains the published decomposition framework and the local original-score argument. Actual component bounds/equality, actual cluster counts for the witness family and actual padding do not assume that certificate.

The question remains **Partial**, and the scoped theorems remain **Claimed**. No claim of complete literature coverage, independent human review, Lean compilation, kernel verification, Comparator success, or Palomar acceptance is made. See `PAPER_LEAN_MAP.md` for exact proof boundaries and `checks/results.json` for reproducible finite evidence.
