# Source audit and scope

Audit date: 2026-11-29. Selected question: `chang2013.1`.

## Sources consulted

| Source | What was checked |
| --- | --- |
| [Chang, Górecki, Eulenstein (2013)](https://doi.org/10.1142/S0219720013420055), indexed [PubMed abstract](https://pubmed.ncbi.nlm.nih.gov/24131054/) | Exact species-tree maximization context; catalogue gives Section 5, p. 1342005-13 as question location. Full publisher PDF could not be retrieved. |
| [Byrka, Gawrychowski, Huber, Kelk, arXiv:0710.3258v3](https://arxiv.org/pdf/0710.3258), final [JDA 2010 article](https://doi.org/10.1016/j.jda.2009.01.004) | Observation 1 and appendix pp. 16–17: MaxRTC is APX-complete, including fixed rooted caterpillar labeling. Reduction uses `ux|v` for each directed arc, so every triplet contains the same taxon `x`. Theorem 1 and discussion give the one-third bound on a fixed tree shape. |
| [Byrka, Guillemot, Jansson (2010), author PDF](https://dflund.se/~jj/Publications/MaxRTC6_DAM_2010.pdf) | Theorem 5: minimally dense MaxRTC is NP-hard. Section 2 distinguishes sparse APX-hardness from dense cases that admit a PTAS. |
| [Bansal et al. (2010)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2846952/) | RF supertrees use full binary output trees on the taxon union, restriction to an input tree's leaf set, and unnormalised cluster symmetric difference. |
| [Bonizzoni, Della Vedova, Dondi (2005)](https://doi.org/10.1016/j.tcs.2005.05.016), [available manuscript](https://citeseerx.ist.psu.edu/document?doi=c47e46066f43909986260af9a9cec5244e529689&repid=rep1&type=pdf) | Standard LCA duplication test: an internal gene vertex duplicates when its image equals that of at least one child. |
| [Górecki and Eulenstein (2012)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3382441/) | Independent primary description of the reconciliation setting and its duplication model. |

The common-anchor and caterpillar promises were checked in the original APX
source, not inferred from its abstract. The dense NP-hardness claim is separate;
this package does not claim APX-hardness for dense profiles.

## What is new in this draft

The complementary-triplet transformation and its exact score identities are
the proposed contribution. The reduction is proved on actual binary species
trees. The LCA-to-score step is proved by recursive-tree induction; it is not
an axiom requiring the desired score behavior. Standard rooted tree restriction
on three leaves is represented by its LCA-defined resolution and literal
five-cluster tree. The formalization does not include a separate generic
pruning implementation, although the independent checker does use one.

The NP/APX conclusions combine the explicit new transformation with cited
external hardness results. Those complexity-class source theorems, their
Turing-machine encodings, and the standard polynomial verification argument
have not been re-formalized in Lean. The theorem file does formalize the exact
many-one witness equivalences, with the same actual species-tree witness, and
the arithmetic inequalities used by the L-reduction.

The Lean drafts have not been compiled. Static source inspection is not
reported as kernel verification. Historical novelty still requires specialist
review; the paper does not assert that no equivalent reduction exists in
the literature.

## Routes considered and boundaries

`farach1995.1` and `bonizzoni2005.1` were considered in initial triage. They
require more source-model analysis before a defensible broad result can be
claimed. No claim was made for them.

For `chang2013.1`, the complement route was pursued for duplication and RF.
It cannot be extended to loss or deep coalescence merely by calling those
costs triplet disagreement: paths suppressed by a three-leaf restriction
can contribute different amounts in different full species trees. Completing
the triplet observations to the full taxon set likewise changes the scores;
the existing hardness proof does not apply to that promise.

The result is therefore a partial answer to the row, with two maximization
directions established in the explicitly stated incomplete-input convention.
