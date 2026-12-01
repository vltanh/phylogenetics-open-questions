# Literature and scope audit

The original literature audit was updated after checking the full chapter and comparing the two repository versions.

## Original question

Section 3 of the original chapter defines the five site-comparison outcomes
on pp. 9–10 and asks on p. 11 when the three pairwise differences are sufficient
and how much information they can lose. Neyman’s equations (2)–(7) already give
the affine reconstruction of the three singleton counts from the differences
and the all-distinct count. His example with pairwise differences `(43,43,12)`
allows seven all-distinct counts, the even integers from 0 to 12. The variant
formalizes the reconstruction and gives the exact fibre and sharp size at
every length. [Neyman’s chapter](https://doi.org/10.1016/B978-0-12-307550-5.50005-8)

## Relevant prior results

- Hobolth and Wiuf (2024), DOI [10.1016/j.tpb.2023.12.004](https://doi.org/10.1016/j.tpb.2023.12.004), establish the equivalence of maximum-likelihood and natural pairwise estimating equations for three sequences in the symmetric two-state model. Their author-hosted abstract explicitly distinguishes larger state spaces and more general models. The present paper identifies binary recovery as known, not as a new discovery.
- Diaconis and Sturmfels (1998), DOI [10.1214/aos/1030563990](https://doi.org/10.1214/aos/1030563990), develop the general integer-fibre approach to conditional distributions. The present rank-one kernel and enumeration are a concrete application of that classical framework.
- Kullback and Leibler (1951), DOI [10.1214/aoms/1177729694](https://doi.org/10.1214/aoms/1177729694), provide the information and sufficiency framework. The conditional exponential-family KL identity is standard in general form; the explicit fibre and parameter contrast identify its application here.

## Contribution claimed in this draft

For this exact five-count compression, the paper collects and proves a uniform finite-sample description: the primitive kernel direction, all feasible shifts, the sharp fibre-size bound at every alignment length, one-count recovery, the complete positive-family sufficiency criterion, and the entire discarded conditional law and its divergence. It does not claim a new general statistical method, a new gene-tree search algorithm, or a measured gain in reconstruction accuracy.

The likelihood-ratio criterion is the definition of sufficiency in Lean, exactly as identified in the paper. The five-class reduction itself may lose information under asymmetric labelled nucleotide models; that earlier loss is not included in this comparison. Families with structural zeros require separate support analysis, apart from the explicitly proved binary and small-sample cases.

The curated package from PR #11 proves the same fibre, positive-family
sufficiency, and conditional divergence results using its own Lean proofs.
It also gives the fixed-length sufficiency classification for arbitrary zero
supports, summary-only enumeration, the relative-entropy chain rule, and
rank-one Fisher-information loss. [Curated package](../../README.md)
