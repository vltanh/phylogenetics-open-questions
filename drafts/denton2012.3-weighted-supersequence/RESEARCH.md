# Research record — denton2012.3

Date: 2026-11-29. Status: proposed exact optimization/hardness advance; bounded novelty check; uncompiled formal draft.

## Selection and prior-work check

The coordinating agent audited the repository's existing PRs and branches before selecting this ID. `denton2012.3` was absent. A previously worked Tuffley–Steel optimizer question is distinct: this directory concerns optimizing the entire alignment of arbitrary input strings, not re-proving the fixed-column Tuffley–Steel law. No global questions table is edited.

The original question concerns the legitimacy of within-column similarity as a homology hypothesis. The tractable mathematical target is the all-input global likelihood objective when gaps are missing. Denton–Wheeler (2012) is an older question, with an explicit computational uncertainty about constructing TIAs. We first reconstructed its actual model and credited its existing qualitative conclusion before attempting an exact refinement.

## Sources checked

| Primary source | What it establishes and what this draft uses |
| --- | --- |
| [Denton–Wheeler 2012, DOI](https://doi.org/10.1111/j.1096-0031.2012.00402.x); [full author-uploaded paper](https://www.researchgate.net/publication/259686562_Indel_information_eliminates_trivial_sequence_alignment_in_maximum_likelihood_phylogenetic_analysis) | Cases 1.1–1.2 pp. 516–517 define the shortest monotypic TIA and illustrate the problem with one-column data; p. 519 calls construction likely NP-hard; p. 525 discusses homology. Qualitative TIA optimality and topology invariance are prior work. |
| [Casanellas–Steel, arXiv:1602.04671v3](https://arxiv.org/html/1602.04671v3); [DOI](https://doi.org/10.1007/s00285-016-1055-8) | Proposition 5 gives equal-input/random-cluster equivalence. Its component probability formula is established background. The finite iid-label sum is our actual Lean starting definition, with bound and equality derived directly. Their edge parameter is a cut probability; ours is retention. |
| [Räihä–Ukkonen 1981, primary PDF](https://www.cs.umd.edu/~gasarch/TOPICS/floodit/SubsequenceA2.pdf); [DOI](https://doi.org/10.1016/0304-3975(81)90075-X) | Binary SCS NP-completeness; used only after an exact likelihood threshold reduction. Maier 1978 alone would not justify binary hardness. |
| [Kimura 1980, primary PDF](https://computingbiology.github.io/docs/kimura1980.pdf); [DOI](https://doi.org/10.1007/BF01731581) | Standard K80 transition formula; used for a sharp fixed-composition counterexample. Path time and two-lineage divergence time must not be conflated. |

Targeted later-literature checks included Wheeler's 2012 textbook discussion, the full equal-input paper, and Machado–Castroviejo-Fisher–Grant 2021, [DOI](https://doi.org/10.1016/j.ympev.2020.106966). Searches on two search engines combined “trivial identity alignment”, “shortest common supersequence”, “weighted supersequence”, “maximum likelihood” and “F81/equal input”. The original paper contains no supersequence formulation. Neither integrating nor coordinating agent found the exact weighted all-input theorem or its full equality characterization in these sources. This is a bounded novelty check, not a claim of exhaustive priority resolution.

## What was established

1. The actual iid-label probability of a component partition factors into component marginals; compatible observed components contribute their forced frequencies. Its upper bound is the product of frequencies of distinct observed letters.
2. An alignment expands to a common word without changing row order; its weight bounds every occurrence-indexed mixture likelihood. A common word yields an explicit greedy zero-edge alignment with at least its weight.
3. These two concrete transformations give exact threshold equivalence, a finite maximum within total input length, an attained global optimum and topology nonidentifiability. The global value remains identical when composition is fitted over any common allowed set.
4. Under strictly interior composition, every optimizer is characterized by optimal expansion and saturation of each site. Every positive-weight partition must have exactly one observed component per observed letter. Shared mixtures require one common partition that works for every site; independent site parameters may choose different cuts.
5. Uniform composition yields the exact SCS decision reduction, so the original computational uncertainty has a definitive NP-completeness answer. The bundled standard dynamic program supplies exact small-instance witnesses.
6. Nonuniform composition can prefer a longer monotypic alignment; the exact `AAC`/`CAA` example separates minimum length from maximum probability.
7. The K80 joint pattern value 5/64 exceeds the best monotypic value 1/16 at uniform composition. Thus a general-GTR extension of this specific characterization would be false.

## Boundaries and what remains open

This does not supply a complete biological definition or statistical assessment of homology. The global equal-input theorem treats gaps as missing, not as observations from an indel likelihood. A fixed positive branch-length lower bound changes the feasible set. General reversible substitution models require different analysis, as the K80 example proves. Polynomial-time algorithms for unrestricted SCS are not claimed. The Python solver is existing dynamic programming and is not extracted from Lean. Human priority review, Lean elaboration, kernel replay and Comparator execution remain pending.

## Collaboration

The integrating agent owned model reconstruction, theorem synthesis, occurrence-indexed optimization, paper and package. A probability agent independently developed and reviewed the finite partition laws and equality certificates. A combinatorics agent developed and reviewed actual subsequence witnesses, gap deletion, finite optimum existence and product saturation. The coordinating agent independently checked source scope, the global argument, fitted-composition extension, the nonuniform example and the K80 computation. Each proof module was reviewed by another agent; no Lean compiler was used.
