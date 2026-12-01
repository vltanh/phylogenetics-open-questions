# Source and novelty audit

Audit date: 29 November 2026. These primary sources delimit the result;
the search is not a certification of novelty.

1. Doyon, Chauve and Hamel (2008), *Algorithms for exploring the space of
   gene tree/species tree reconciliations*, §§2 and 6.
   [Primary manuscript](https://www.cecm.sfu.ca/~cchauve/Publications/RCG08b.pdf),
   [DOI](https://doi.org/10.1007/978-3-540-87989-3_1).
   Definition 1 is binary and uses vertices for speciations, edges for
   duplications. The conclusion asks about nonbinary trees. Its root convention
   is supported by `--pin-root`. Binary counting/exploration is prior work.
2. Doyon, Chauve and Hamel (2009), *Space of Gene/Species Trees Reconciliations
   and Parsimonious Models*, §§2 and 6.
   [Primary manuscript](https://www.cecm.sfu.ca/~cchauve/Publications/JCB_RCG08_2.pdf),
   [DOI](https://doi.org/10.1089/cmb.2009.0095).
   The repeated nonbinary question is one research direction, not a second
   claimed result. The binary skipped-vertex loss count must change at hard
   polytomies: missing daughters at the retained event also matter.
3. Vernot, Stolzer, Goldman and Durand (2008), *Reconciliation with Non-Binary
   Species Trees*, especially §§3 and 5.
   [Primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC3205801/),
   [DOI](https://doi.org/10.1089/cmb.2008.0092).
   Hard and soft species polytomies, conditional duplications and combining
   losses require care. Our literal hard-event model does not solve the
   optimization over unknown histories or their PCC recurrence. Their view
   of nonbinary gene input as uncertainty prevents interpreting our hard
   vertices as arbitrary unresolved gene polytomies.
4. Zheng, Wu and Zhang (2012), *Reconciliation of Gene and Species Trees With
   Polytomies*, version 2.
   [Author preprint](https://arxiv.org/abs/1201.3995).
   Establishes hardness for binary-refinement optimization of both trees.
   That result is not a hardness result for the fixed hard-map class here,
   and is not reannounced as new.
5. Jacox, Weller, Tannier and Scornavacca (2017), *Resolution and reconciliation
   of non-binary gene trees with transfers, duplications and losses*.
   [Primary article](https://academic.oup.com/bioinformatics/article/33/7/980/2883389),
   [DOI](https://doi.org/10.1093/bioinformatics/btw778),
   [PubMed record](https://pubmed.ncbi.nlm.nih.gov/28073758/).
   Supplies subset/tripartition methods for unresolved gene trees. We do not
   claim the generic grammar or the soft-resolution optimization as novel.

## What was actually selected

The tractable hard-speciation subcase has a faithful local model and useful
complete profiles. It avoids inventing a biologically different multiple-
duplication event. The main contribution offered for review is the explicit
daughter/loss-correct extension, concrete order structure and accompanying
formal specification/implementation. The complete soft-polytomy question
remains open in this package. None of the searches found a primary source
settling this precise package's statements; that limited observation is not
evidence that all of them are novel.
