# Source and priority audit

## Original question

Row `berger1991.2` in the supplied `questions.tsv` asks for a more selective way of choosing refinement groups, potentially by evaluating all `2^(n−1)−1` bipartitions and following the best. It attributes the suggestion to the discussion on p.484 of Berger and Munson (1991).

Primary source: M. P. Berger and P. J. Munson, *A novel randomized iterative strategy for aligning multiple protein sequences*, CABIOS 7(4), 479–484, 1991, [DOI](https://doi.org/10.1093/bioinformatics/7.4.479), [PubMed](https://pubmed.ncbi.nlm.nih.gov/1747779/). The public abstract confirms random splitting and subsequent profile alignment. The original full PDF was not available, so the discussion-page wording relies on the supplied catalogue transcription. No claim about the original program's exact default scoring or weighted-pair support is made.

## Later primary literature checked

- R. C. Edgar, *MUSCLE: a multiple sequence alignment method with reduced time and space complexity*, BMC Bioinformatics5:113,2004, [DOI](https://doi.org/10.1186/1471-2105-5-113), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC517706/). Stage3 explicitly selects guide-tree-edge bipartitions, extracts their profiles, realigns them, and accepts objective improvements. This supplies a practical restricted split policy, not a complexity classification of searching all row bipartitions.
- J. Kececioglu and D. Starrett, *Aligning alignments exactly*, RECOMB2004,85–96, [DOI](https://doi.org/10.1145/974614.974626), [author PDF](https://www2.cs.arizona.edu/~kece/Research/papers/KS04.pdf). Its NP-completeness concerns aligning two given profiles with exact affine-gap counts. Here each chosen split has only three profile alignments; the hard operation is choosing the split.
- M. R. Garey, D. S. Johnson and L. Stockmeyer, *Some simplified NP-complete graph problems*, Theoretical Computer Science1(3),237–267,1976, [DOI](https://doi.org/10.1016/0304-3975(76)90059-1), [university-hosted scan](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/JohnsonDavid2.pdf). The primary abstract was checked in the downloaded scan and states the completeness of Simple Max-Cut. That established result is the complexity starting point; it is not re-proved or claimed as new here.

Searches included combinations of “multiple sequence alignment,” “iterative refinement,” “best bipartition,” “split selection,” “maximum cut,” and “NP-hard.” They found general alignment reductions and tree-based refinement schemes, but no exact result matching the restricted one-column split-selection formulation. This limited search is not a proof of publication priority.

## Repository freshness

The supplied round2 audit contains 213 PR records. Searching their complete stored records for `berger1991.2`, `best split`, `split selection`, `maximum cut`, and `max-cut` found no match. `berger1991.1` is already addressed separately by PR107, which characterizes four-row local refinement traps; the present question concerns best-split computation for arbitrary row counts. The directories and submissions are separate.

## What is and is not claimed

The formal results are exact cut equivalence, a three-letter weighted reduction, the two-letter easy case, unweighted reductions with a growing residue alphabet, the gap-triangle easy case, and a guarded four-residue reduction that forbids adjacent opposite-profile gaps. The strongest unweighted construction also uses a common guard and forbids those adjacencies; its data distances are5/6 and guard-distance3. The three-edge subdivision and classical Max-Cut results are established techniques. Potential novelty lies in isolating the group-choice problem under these restricted alignment models.

The fixed-three-letter and guarded four-letter theorems use independently supplied pair weights, restricted to 0/1 in the hard family. They do not claim that those weights were part of Berger–Munson's original implementation. The unweighted construction has a variable alphabet and an input substitution matrix. These results do not settle unweighted fixed-alphabet scoring, convergence speed, or final biological accuracy. The one-column model permits adjacent opposite-profile gaps; the guarded construction removes that limitation with actual length-two rows and the complete allowed path list `DD`, `HDV`, `VDH`.

The count-vector formula supplies an additional exact implementation for unweighted fixed-alphabet data. Its elementary counting argument and finite checks are documented, but it is explicitly outside the Lean targets. The Lean reduction does not encode computational-complexity classes or import an axiom asserting Max-Cut hardness. NP-completeness is the conventional consequence of the explicit polynomial reduction and the cited primary theorem.

All proof scripts are source-reviewed drafts. No Lean compiler, kernel, Comparator, NanoDa, external submission, or human line-by-line review is claimed.
