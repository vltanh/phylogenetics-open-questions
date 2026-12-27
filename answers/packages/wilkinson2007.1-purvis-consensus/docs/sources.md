# Primary-source and novelty audit

Audit date: 29 November 2026. Scope: previously unknown **Purvis MRP*** cells, not the already documented unstarred failures.

## Method and question

1. **Wilkinson, Cotton, Lapointe and Pisani (2007), “Properties of Supertree Methods in the Consensus Setting,” Systematic Biology 56(2):330–337.** [DOI](https://doi.org/10.1080/10635150701245370). The [full author-uploaded manuscript](https://www.researchgate.net/publication/6364757_Properties_of_Supertree_Methods_in_the_Consensus_Setting) supplies definitions and Table 2. Star means strict consensus of all optimal trees. The Purvis MRP* row has `?` in co-Pareto C/T/N and sub-Pareto T/N, while Pareto T/N is already `n`. Those five question marks are the exact target. The broad catalogue row asks for more than this one method and remains partial.

2. **Wilkinson et al. (2005), “The Shape of Supertrees to Come: Tree Shape Related Properties of Fourteen Supertree Methods,” Systematic Biology 54(3):419–431.** [DOI](https://doi.org/10.1080/10635150590949832); [full primary article text](https://www.academia.edu/11512283/The_shape_of_supertrees_to_come_tree_shape_related_properties_of_fourteen_supertree_methods). The methods section explicitly uses clade members as 1, sister-group members and root as 0, and other leaves as missing for Purvis encoding. Matrix columns receive equal weight and candidate trees in the reported analyses are binary. Our actual vertex-coloring parsimony uses that encoding and additionally verifies every multifurcation.

3. **Wilkinson, Thorley, Pisani, Lapointe and McInerney (2004), “Some Desiderata for Liberal Supertrees.”** [Author manuscript](https://mural.maynoothuniversity.ie/id/eprint/411/1/bIOL58.pdf), §3.1 independently states the same Purvis coding. §§4.8–4.9 already describe unstarred failures; these are prior art. They do not settle the five starred cells explicitly left unknown in 2007.

4. **Fischer and Hendriksen (2025), “Refinement-stable and non-contradictory consensus and supertree methods,” Discrete Applied Mathematics 368:1–17.** [DOI](https://doi.org/10.1016/j.dam.2025.02.007); [primary preprint](https://arxiv.org/html/2102.04502v4). Audited as a subsequent treatment of nearby consensus axioms. Its standard-MRP discussion does not supply a resolution of these particular Purvis MRP* cells.

## Bounded subsequent-work search

Queries included `"Purvis MRP" "sub-Pareto"`, `"Purvis" "co-Pareto" supertree consensus`, `"Purvis MRP" "Pareto"`, and `"Purvis" "strict consensus" "co-Pareto"`, across two search engines. Returned work included the original studies, the 2011 majority-rule supertree paper, and PhySIC. No located primary source resolved these five starred entries. General statements that MRP fails co-Pareto do not by themselves establish the specifically unknown Purvis strict-consensus variant.

No exhaustive citation-network or subscription-database search is claimed. Priority remains subject to author/expert literature review.

## Repository work avoided

Earlier work on Wilkinson `.2` (MSS unanimity/weight cone), `.3` (triplet Pareto), `.6` (majority properties), as well as published resolutions recorded for `.4`, `.5`, and `.7`, was not repeated. The generic retained-fork finite-cover technique in the MSS package is reused with attribution; that does not supply this method's character scores, counterexample or weight region.

## Metadata schema provenance

`checks/formalization-v0.4.schema.json` was fetched from the official [formalization.yaml repository](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json), Git blob `19f4a46a1bc0e4798dca7bcb7ed57281b1c8c996`. The schema is cached so package validation is reproducible without a network lookup. Schema validation does not certify Lean correctness or Palomar acceptance.
