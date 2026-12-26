# Research record for `satchmo.2`

## Original orientation decision

In Edgar and Sjölander (2003), §2.5 Equation (4) divides the directional Viterbi log-odds by the template profile's number of nodes and the target alignment's total sequence weight. Section 2.8 Step 2 first uses the average in Equation (5) to select a pair, then selects the direction using Equation (4). Section 2.7 gives the subsequent match-state alignability mask. Section 5, p. 1411 asks for a better score for the second decision. The draft compares the two directional outputs of a fixed cluster pair after projecting both onto the same input column coordinates and applying the mask. [SATCHMO, §§2.5–2.8 and §5](https://doi.org/10.1093/bioinformatics/btg158)

## Previous work

- Edgar and Sjölander (2004), §3.5, p. 1312, compare the same target/template roles in COACH. For alignment global to the HMM and local to the target, they use the shorter profile as template, based on weak evidence that they do not present. For local or global boundaries, their tested features, including log-odds against different null models, did not identify the better direction and they choose arbitrarily. Section 4 identifies the COACH alignment procedure as the iterated step of SATCHMO. Table 1 compares complete profile alignment methods and options. It gives no controlled short-versus-long template comparison. Section 3.2 treats over- and underalignment separately in its accuracy measures. [COACH, §§3.2, 3.5, 3.7 and 4](https://academic.oup.com/bioinformatics/article-pdf/20/8/1309/48905405/bioinformatics_20_8_1309.pdf#page=4)
- Barrett, Hughey and Karplus (1997), cited in the question, study how to score alignments for protein discrimination. A score measuring how surprising a hit is can still leave the quality ordering of the two alignments undetermined. In a later study, Karplus et al. used a reverse-sequence null to calibrate detection scores. [Scoring hidden Markov models](https://doi.org/10.1093/bioinformatics/13.2.191), [Calibrating E-values for hidden Markov models using reverse-sequence null models](https://doi.org/10.1093/bioinformatics/bti629)
- Hagopian et al. (2010) use MAFFT and guide-tree subgroups to skip lower SATCHMO merges, then use SATCHMO for the higher-level procedure. The method does not give a replacement orientation score in those merges. [SATCHMO-JS, Methods and Fig. 1](https://doi.org/10.1093/nar/gkq298)
- Position-scoring packages can align profiles by a single symmetric objective, and benchmarks of local profile alignment optimize column scores and gap parameters. That changes the alignment generator. The question asks which template to choose from two already selected SATCHMO routes. [Wang and Dunbrack, Scoring profile-to-profile sequence alignments](https://pmc.ncbi.nlm.nih.gov/articles/PMC2279992/)

The existing catalogue, earlier research packages, pull request search in all states for the stable ID and the terms SATCHMO, SATCHMO-JS, and COACH, and the pinned PR label ledger revealed no prior direct answer record for this question. The ledger is the archive named in the catalogue specification. [PR label audit](https://github.com/vltanh/phylogenetics-open-questions/blob/c1aa1ecb6a157f801dfb823e7cba287bd285255b/docs/pr-label-audit.tsv)

## Result and scope

The criterion compares the cross-profile pairs retained by either candidate. It evaluates weighted false and missed pairs over all increasing reference matchings containing trusted pairs and excluding forbidden pairs. Theorem 1 gives sharp endpoints and a sufficient and necessary certificate for uniform weak dominance under this evidence. Minimizing the worse possible regret provides a direction even when the endpoint interval crosses zero. Theorem 2 shows why a uniform guarantee is impossible when both candidates remain feasible and their cross-losses are positive. Theorem 3 gives the exact update when another valid witness becomes available.

Witnesses and exclusions are supplied externally. The proposal requires access to both directional tracebacks and a reference model that preserves the input columns. It gives no calibrated witness selection procedure, controlled benchmark against Equation (4), or claim about overall SATCHMO tree accuracy. The finite checks enumerate all reference matchings for each case and check both endpoint and regret formulas. For the update they compare against fresh enumeration after each inserted witness.

| Paper | Lean declaration in `WitnessOrientation` |
| --- | --- |
| Theorem 1 and its attained endpoints and dominance certificates | `loss_difference_bounds` |
| Worst-regret formulas after Theorem 1 | `minimax_regrets` |
| Theorem 2, both cross-loss characterizations | `uniform_choice_iff_zero_cross_loss` |
| Theorem 3, interval of conflicting indices | `incompatible_range` |
| Theorem 3, witness insertion effects on optional and forced mass | `optional_anchor_update` |

The Lean statements use zero-based column coordinates. The array algorithm, segment tree, and runtime bounds are given in the paper. All five formal proofs remain unfinished and compilation is deferred.
