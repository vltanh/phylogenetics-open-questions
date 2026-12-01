# Source and selection ledger

Checked 29–30 November 2026. No claim of exhaustive novelty certification is made.

## Selected question: distique.1 (2016)

Erfan Sayyari and Siavash Mirarab, *Anchoring quartet-based phylogenetic distances and applications to species tree reconstruction*, BMC Genomics 17, 783 (2016).

- DOI: https://doi.org/10.1186/s12864-016-3098-z
- Open full text: https://link.springer.com/article/10.1186/s12864-016-3098-z
- PMC: https://pmc.ncbi.nlm.nih.gov/articles/PMC5123309/
- Exact source locations: Definition 2, equation (5); Lemma 1; Methods, “Distance-sum”; Methods, “Choosing anchors”; implementation details in “Experimental setup”.

The source defines the log-probability double-anchor distance and discusses averaging available entries from disjoint anchor pairs. Its informal large-anchor conjecture motivates the counterexample. Theorem 3 establishes additivity for all-pairs averaging, while the Methods describe consensus preprocessing and repeated rounds of targeted anchoring. Experimental setup reports FastME, and the Results specify its balanced minimum evolution objective with SPR moves as the default. This package targets fixed matching plus NJ and preserves those distinctions. The source's “one missing” statement is corrected to one or two as appropriate.

Searches for DISTIQUE, distance-sum, sparse anchors, inconsistency, counterexamples and the cited conjecture found the original article, thesis and software descriptions, but no prior counterexample to the precise theorem here. This is a limited primary-source screen, not proof of novelty.

## Older candidate parked as established: willson1999.1

Willson's 1999 question asks for trusted quartet queries that determine a new taxon's placement using few selected quartets. Truszkowski, Hao and Brown, *Towards a practical O(n log n) phylogeny algorithm*, Algorithms for Molecular Biology 7, 32 (2012), explain the balanced ternary node-query search and exact placement when the queries are correct, extending their earlier error-tolerant algorithm. This covers the basic proposed route; it was not treated as a new result.

- https://doi.org/10.1186/1748-7188-7-32
- https://pmc.ncbi.nlm.nih.gov/articles/PMC3561654/
- Exact locations: “Definitions” and “Summary of our previous work”, in particular the node query and correct-query traversal of the search tree.

## Candidate parked as established: tree-qmc.3

Han and Molloy's 2025 weighted TREE-QMC paper already handles nonbinary input. Appendix B explains refining polytomies while assigning zero support and length to the new edges, then using the direct weighted quartet-graph computation. This is distinct from giving arbitrary resolutions positive quartet weight. Reimplementing that construction would not answer an unresolved question with a new algorithm.

- *Improved Robustness to Gene Tree Incompleteness, Estimation Errors, and Systematic Homology Errors with Weighted TREE-QMC*, Systematic Biology 74(5), 758–775 (2025).
- https://doi.org/10.1093/sysbio/syaf009
- https://academic.oup.com/sysbio/article/74/5/758/8042591
- Exact location: Appendix B, “Strategy for Computing Weighted Bad Edges and Good for Subproblem”; also “Multilabeled and nonbinary gene trees”.

## Other candidate screened

`davidson2018.1` asks for a QMC modification recovering a tree from its EQS or a linear-size definitive quartet set. The original paper was read far enough to confirm the precise question. No new theorem was established here; reconstruction from linked/definitive systems needs a more specific novelty and algorithm audit. It was parked in favor of the concrete DISTIQUE family.

- https://doi.org/10.1109/TCBB.2016.2638911
- Section 4, Question 1.

## Relation to existing repository work

Existing PR descriptions through #52 were screened, including the earlier species-tree packages #19, #34 and #48. The earlier packages and later QDC and weighted ASTRAL source notes address different summaries of quartet information. The current repository search found no other fixed-matching distance-sum counterexample. This package does not reuse their research claims. The requested fixing-taxon package supplies the layout and dependency pins.
