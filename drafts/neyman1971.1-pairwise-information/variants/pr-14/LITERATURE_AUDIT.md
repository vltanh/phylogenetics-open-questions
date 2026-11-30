# Literature and scope audit

Audit date: 29 November 2026. This is a targeted source check, not an exhaustive novelty certification.

## Original question

The catalogue's `neyman1971.1` quotes the question from Section 3, p. 11 of Jerzy Neyman's *Molecular Studies of Evolution: A Source of Novel Statistical Problems* (1971), DOI [10.1016/B978-0-12-307550-5.50005-8](https://doi.org/10.1016/B978-0-12-307550-5.50005-8). It explicitly compares five site-comparison outcome counts on three taxa with their three pairwise difference counts. The accessible book preview did not include p. 11; the question's location and wording were taken from the supplied catalogue.

## Relevant prior results

- Hobolth and Wiuf (2024), DOI [10.1016/j.tpb.2023.12.004](https://doi.org/10.1016/j.tpb.2023.12.004), establish the equivalence of maximum-likelihood and natural pairwise estimating equations for three sequences in the symmetric two-state model. Their author-hosted abstract explicitly distinguishes larger state spaces and more general models. The present paper identifies binary recovery as known, not as a new discovery.
- Diaconis and Sturmfels (1998), DOI [10.1214/aos/1030563990](https://doi.org/10.1214/aos/1030563990), develop the general integer-fibre approach to conditional distributions. The present rank-one kernel and enumeration are a concrete application of that classical framework.
- Kullback and Leibler (1951), DOI [10.1214/aoms/1177729694](https://doi.org/10.1214/aoms/1177729694), provide the information and sufficiency framework. The conditional exponential-family KL identity is standard in general form; the explicit fibre and parameter contrast identify its application here.

## Contribution claimed in this draft

For this exact five-count compression, the paper collects and proves a uniform finite-sample description: the primitive kernel direction, all feasible shifts, the sharp fibre-size bound at every alignment length, one-count recovery, the complete positive-family sufficiency criterion, and the entire discarded conditional law and its divergence. It does not claim a new general statistical method, a new gene-tree search algorithm, or a measured gain in reconstruction accuracy.

The likelihood-ratio criterion is the definition of sufficiency in Lean, exactly as identified in the paper. The five-class reduction itself may lose information under asymmetric labelled nucleotide models; that earlier loss is not included in this comparison. Families with structural zeros require separate support analysis, apart from the explicitly proved binary and small-sample cases.

No source author has been contacted. Human review of mathematical significance and novelty remains appropriate before submission.
