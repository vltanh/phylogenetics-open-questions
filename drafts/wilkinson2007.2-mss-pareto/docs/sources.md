# Question selection and source audit

Audit date: 2026-11-29. This is a bounded literature check, not a claim that every later paper has been reviewed.

## Selection ledger

| Candidate | Assessment | Decision |
| --- | --- | --- |
| `steel2000-supertrees` | Important general extension questions, but substantial later literature and no concrete short proof identified in initial triage. | Deferred. |
| `wilkinson2007` triplet-fit and quartet-fit questions | Existing repository PRs already treat triplet fit; later published work answers quartet questions. | Avoided duplication. |
| `wilkinson2007.2`, duplication-only GTP | The catalogue records a later published counterexample. | No new claim. |
| `wilkinson2007.2`, most similar supertree (MSS) | An explicit negative example could settle the remaining universal triplet-property question. The objective has a finite, independently checkable representation. | Selected. |

The substantive deliverable is a three-input counterexample with a **unique** conflicting optimum over binary and multifurcating candidates, strengthened to an exact four-inequality description of its entire weight cone. This also avoids dependence on a tie-breaking rule or strict-consensus convention.

## Primary sources inspected

1. **Wilkinson, Cotton, Lapointe and Pisani (2007), _Properties of Supertree Methods in the Consensus Setting_, Systematic Biology 56:330–337.** [DOI](https://doi.org/10.1080/10635150701245370). This is the source of catalogue question `wilkinson2007.2`. The repository's `questions.tsv` row was read, together with the earlier PR audit. The publisher's full PDF could not be retrieved in this session (HTTP 403); exact question attribution therefore follows the catalogue, not a claimed fresh full-text reading. The original paper should be checked by a human before presenting this as a settled historical open question.

2. **Creevey, _CLANN: Construction of Supertrees and exploration of phylogenomic information from partially overlapping datasets_, version 3 manual (2004/2005), pp. 11–15.** [Author/institution-hosted manual](https://pure.aber.ac.uk/ws/portalfiles/portal/2544124/Creevey_2005_Clann_Construction_of_Supertrees_and_exploration_of_phylogenomic_information_from_partially_overlapping_datasets.pdf). The method section was read. MSS compares path-length matrices by sums of absolute differences, after restriction to the source leaf set. It discusses normalization by the number of pairwise comparisons. The manual counts intervening internal nodes; for distinct leaves this is edge count minus one, which cancels in every difference. With identical leaf sets the normalizing factor is common to all input terms and cannot change the optimizer.

3. **Creevey and McInerney (2005), _Clann: investigating phylogenetic information through supertree analyses_, Bioinformatics 21:390–392.** [DOI](https://doi.org/10.1093/bioinformatics/bti020). Software/method attribution; the detailed objective was taken from the preceding author manual.

4. **Wilkinson et al. (2005), _The Shape of Supertrees to Come_, Systematic Biology 54:419–431.** [DOI](https://doi.org/10.1080/10635150590949832), [institutional record](https://research.aber.ac.uk/en/publications/the-shape-of-supertrees-to-come-tree-shape-related-properties-of-/). The indexed author-paper text identifies the MSS criterion as Manhattan comparison of equal-branch-length path matrices. This supports the objective convention, not the claimed absence of later counterexamples.

5. **Markin and Eulenstein (2016), _Manhattan Path-Difference Median Trees_, ACM BCB, pp. 404–413.** [DOI](https://doi.org/10.1145/2975167.2975209), [full author-hosted paper](https://markin-alex.github.io/documents/papers/manhattan-pdd-acm.pdf). Full PDF downloaded and text read, including Sections 2–3 and 7; searched for Pareto, unanimity, consensus, rooting and outgroup. It defines unit-edge pair distances, proves hardness and develops ILP and local-search algorithms. No Pareto or unanimity theorem was found. Its main rooted setting uses binary trees; the present rooted variant permits multifurcations as well.

6. **Markin and Eulenstein (2019; online 2017), _Computing Manhattan Path-Difference Median Trees: A Practical Local Search Approach_, IEEE/ACM TCBB 16:1063–1076.** [DOI](https://doi.org/10.1109/TCBB.2017.2718507), [published abstract](https://pubmed.ncbi.nlm.nih.gov/28650824/). The abstract and authors' publication listing were inspected. They describe hardness, an ILP and faster local search. Full journal text was not inspected; absence of a relevant theorem there is not certified.

Targeted searches also combined “most similar supertree”, “Manhattan path-difference”, “Pareto”, “unanimity”, “triplets”, and “consensus”. They did not identify a prior published version of this witness or a general positive theorem contradicted by it. This is a novelty screen, not a proof of novelty.

## Model and scope audit

- Six ingroup labels and one common outgroup are present in every tree. Trees have unit edges. Continuous branch-length optimization is outside the claim.
- The primary model is unrooted on seven leaves, rooted for triplet interpretation at the outgroup neighbour. The counterexample is also checked after deleting all outgroup-pair terms while retaining the ingroup root.
- The proof quantifies over arbitrary valid binary refinements with retained/collapsed internal edges. Every ordinary multifurcating candidate has such a presentation. Binary-only optimization is not assumed.
- The finite table is an explicit cover, proved closed under every semantic join. The proof requires coverage; it does not assume that an opaque list happens to enumerate all trees.
- “Unique” means unique retained split family/topology, allowing arbitrary child order and redundant refinement presentations.
- The four-halfspace theorem is exact for this profile. It does not characterize every possible MSS unanimity failure or establish a minimum number of taxa.

## What remains open

No minimality claim is made for six ingroup taxa or three input trees. A structural classification of all MSS profiles preserving unanimous triplets remains open here. Efficient detection of endangered unanimous triplets in large profiles is also not supplied. The source-reviewed Lean draft has not been compiled, and Comparator/NanoDa have not been executed.
