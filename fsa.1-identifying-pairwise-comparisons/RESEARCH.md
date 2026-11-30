# Selection, prior-work and novelty audit

Audit dates: 2026-11-29–30. This is an evidence record, not a guarantee that every related publication was found.

## Original question and choice

`fsa.1` is a theoretical Statistical alignment question from Bradley et al. (2009), [DOI 10.1371/journal.pcbi.1000392](https://doi.org/10.1371/journal.pcbi.1000392), Methods, Optional components, “Selection of a subset of pairs for alignment speedup,” p. 5. The unchanged catalogue record is in [audit/question.json](audit/question.json).

The authors ask which sequence pairs to compare to obtain the best alignment with few comparisons. This draft isolates exact homology information, retaining their explicit identification of an alignment with its homology relation. That specialization supports a complete characterization, an executable certifier and a genuine unweighted hardness result. It does not settle the authors' broader statistical objective.

## Repository audit before selection

The parent research agent fetched remote refs, inventoried all branch trees and `git log --all` paths, and inspected all 286 then-existing open and closed pull requests. Identifier searches also covered historical file contents, since the absence of a dedicated directory does not mean an approach was never attempted. A final refreshed all-state PR search and scan of 6,757 remote-history text blobs found no collision for `fsa.1`.

The baseline of this worktree was `0960bcc7` on `origin/main`. Search terms included the exact ID `fsa.1`, “Fast Statistical Alignment,” “pairwise comparisons,” “selection of pairs,” and the neighboring 2000–2010 Statistical alignment IDs. No prior `fsa.1` proof, draft, directory or PR was found. [audit/prior-statistical-alignment-prs.json](audit/prior-statistical-alignment-prs.json) preserves the eight existing question/PR associations used for exclusion.

Relevant exclusions were substantive, not just directory-name filtering:

| Candidate | Why it was excluded or deprioritized |
|---|---|
| `hein2000.8` | Already addressed in `hein2000.8-equilibrium-sequence-rebirth`, PR [257](https://github.com/vltanh/phylogenetics-open-questions/pull/257). |
| `redelings2005.4` | Existing reversal result, PR [254](https://github.com/vltanh/phylogenetics-open-questions/pull/254). |
| `rivas2008.2` | Existing branching classification, PR [256](https://github.com/vltanh/phylogenetics-open-questions/pull/256). |
| `chindelevitch2006.1`, `.2` | Earlier repository screening/parked approaches found in historical text. Binary-tree unit-cost IPP remains open; recent deletion-only algorithms do not resolve it. Excluded under the user's no-repeat requirement. |
| `miklos2004.1` | Earlier repository screening found. The requested broad HMM approximation direction also has substantial published progress in [Holmes 2020](https://doi.org/10.1534/genetics.120.303630), so it should not be repackaged as new. |
| Eddy significance-calibration directions | Elementary likelihood-ratio tail bounds did not supply a sufficiently specific new advance during the timebox. |

The recent deletion-only reference is [“Algorithms to reconstruct past indels: the deletion-only parsimony problem” (2025)](https://doi.org/10.1371/journal.pcbi.1012585). It was used to avoid mistaking a restricted-model solution for a resolution of bounded-degree IPP.

## Literature search and primary-source findings

Searches combined the FSA title and open-question wording with “pair selection,” “sparse pairwise,” “multiple alignment reconstruction,” “unique alignment,” “homology equivalence,” “minimum topic connected overlay,” and “subset interconnection design.” Primary papers, not search snippets alone, determined the scope below. A second agent independently checked the FSA ontology, Miller's full paper, and the topic-connectivity background.

| Source | What was already established | Relationship to this draft |
|---|---|---|
| [Bradley et al. 2009](https://doi.org/10.1371/journal.pcbi.1000392) | Pairwise posterior inference, annealing construction and optional sparse comparison selection; alignment represented by homology. | Supplies the question and semantics. No theorem here guarantees the accuracy of inferred posteriors or annealing. |
| [Webb Miller 1993](https://doi.org/10.1093/bioinformatics/9.2.169), especially Algorithm pp. 171–172 | Graph of selected pairwise comparisons and construction of consistent columns; also self-alignments and motif blocks. | Pair-graph representation and consistency reconstruction are credited as established. The inspected paper does not state the present iff criterion for complete variable-support homology partitions with queried negatives and row-order constraints. |
| [Hosoda et al. 2012](https://doi.org/10.1016/j.tcs.2011.12.033), [arXiv 1107.2443](https://arxiv.org/abs/1107.2443) | Minimum Topic-Connected Overlay complexity and approximation results. | Positive column connectivity is an instance of this established framework. General topic-connectivity hardness is not a new contribution. |
| [Hosoda et al. 2015 Corrigendum](https://doi.org/10.1016/j.tcs.2014.11.001), TCS 562:660–661 | Corrects Theorem 8 of the 2012 paper, concerning data reduction/kernelization. | No result or data-reduction rule from the corrected theorem is used here. |
| [Chen et al. 2015](https://doi.org/10.1137/140955057), [primary author manuscript](https://www.uni-marburg.de/de/fb12/arbeitsgruppen/algorith/paper/subset-interconnection-sidma.pdf) | Subset Interconnection Design, prior rediscoveries and hardness including support size three. | Confirms that merely imposing connected supports is old. The draft explicitly proves the extra ordered-alignment realization and exact query cost. |
| [Karp 1972](https://doi.org/10.1007/978-1-4684-2001-2_9) | Vertex Cover NP-completeness. | External classical complexity theorem; no Lean axiom is introduced for it. |

The 1993 pairwise-alignment article is by **Webb Miller**, not John Kececioglu; the latter's 1993 Maximum Weight Trace work is a different publication.

## What is claimed, and what is not

The candidate new statements are the complete positive/negative uniqueness characterization for actual ordered sequences, its constructive split/merge witnesses, and the guarded reduction proving an exact unweighted minimum-certificate identity. The observation-only certifier is the algorithmic consequence of the characterization. The paper gives a complete direct proof, avoiding dependence on undocumented folklore reductions.

The triangle connectivity gadget and the general subset-connectivity problem are not claimed as inventions. An initially considered weighted-cost route was superseded by the stronger unweighted construction; no weighted result is claimed. No approximation hardness is inferred from the additive `5m−2` offset. No benchmark improvement or empirical biological claim is asserted.

No located publication answered the original FSA question in full. The ideal exact-information specialization is completely characterized here, while statistical accuracy, randomized sampling performance and optimal adaptive querying remain open. Independent human review and a broader citation-chain search could still reveal an earlier equivalent theorem.
