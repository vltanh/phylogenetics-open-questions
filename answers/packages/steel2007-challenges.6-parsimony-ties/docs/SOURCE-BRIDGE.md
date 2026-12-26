# Admissibility and tie rules

[SC3, pp. 5–6](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf#page=5) asks whether another method can recover the true tree with weakly greater probability everywhere and strictly greater probability somewhere. Steel’s SC3 leaves the choice among minimizers unspecified. There is no common yes or no answer even for deterministic MP in the same experiment. A fixed priority is admissible and a data-dependent choice is dominated for n ≥ 5 and k ≥ 4. Uniform tie breaking is inadmissible in that range. The finite support criterion applies to every fixed size. Maximum likelihood is a separate question.

## Representation

The vertices are the labelled leaves and n−2 internal labels. Connectivity and the degree constraints imply a tree by the degree sum. `representsTrees` chooses one representative modulo relabelling internal vertices. The uniform root factor times the product over ordered representatives of the undirected edges gives the probability of a full assignment because the transition matrices are symmetric. `siteLaw` sums these probabilities over assignments extending one column. `correct` uses the same parameters for all columns.

The support criterion and fixed-priority theorem are proved for the graph likelihood. The boundary induction assumes class symmetry and triangular limiting laws. The transfer theorems use local score and moment hypotheses in hasPairs or experiments. The manuscript derives these hypotheses from the tree, proves openness, and invokes quantifier elimination. The unconditional stochastic_ties_dominated statement at sixteen sites is a proposition in TreeGoals without a kernel proof.

| Solution declaration | Manuscript |
|---|---|
| `site_bounds` | Theorem 2, likelihood bounds per column |
| `bounds` | Theorem 2, common parameter on all sites |
| `priority_unique` | Theorem 2, uniqueness under weak improvement |
| `priority_admissible` | Theorem 2, admissibility of fixed priority |
| `criterion` | Theorem 1, support criterion |
| `monotone_failure` | Theorem 1, enlarging support |
| `boundary_admissible` | Theorem 3, induction given triangular boundary laws |
| `dominates_of_tests` | Theorem 6, aggregation of signed tests |
| `independent` | Lemma 5, product of expectations |
| `identity` | Lemma 5, expected signed test |
| `positive_factors` | Lemma 5, positivity in the channel equations |
| `square_gain` | Lemma 5, squared contrast under the moment equations |
| `conflict` | Lemma 4, incompatibility of simultaneous savings |
| `tied` | Lemma 4, compensation given the restriction bounds |
| `discrete` | Lemma 4, possible statistic values |
| `separate` | Theorem 6, nearby distinct pendant probabilities |
| `local_from_twigs` | Theorem 6, density from the pendant factor |
| `positive_ties` | Theorem 6, positive support given local pairs |
| `pure_switch` | Theorem 6, deterministic domination given the local experiments |

## Hypotheses used by the reductions

- `direction` requires zero totals and permits a loss of mass only at decisions used by the rule. `criterion` eliminates the competing stochastic rule. The [real quantifier elimination procedure](https://www.math.purdue.edu/~sbasu/raag_survey2011_final-sep4-2014.pdf#page=5) is an external algorithm.
- `constantOn` groups equiprobable observations. `triangular` requires boundary likelihoods constant on selected classes and zero elsewhere. For one site use the partition into equal-state blocks, ordered by the number of blocks. Theorem 3 constructs the boundary parameters by a convex extension.
- `Observations.read` recognizes the special columns. `realizes` gives the target costs. `restriction` encodes the restriction to fixed representatives. A saving forces a cherry incident with the specified member of the original pair and an extra anchor change. `Pattern.key` records that member and `Pattern.side` distinguishes the outside leaf E from leaves C and D.
- `Channel.models` lists the moment identities from the central edge in Lemma 5. In the paper’s notation `b` represents the binary mass β, `u` the signed response of the cherry, and `v,w,z` the positive responses of the outside clades. `Contrast.flip` exchanges the roles of C and D. `hasPairs` requires these facts together with the pendant difference formula. `experiments` uses the corresponding density hypothesis. The paper supplies the tree construction for every recipient.
- `denseGain` quantifies over neighborhoods inside the legal branch box. Polynomial continuity implies openness. The deterministic construction returns a single tree on every alignment, and the full-support construction preserves the minimizers receiving positive mass.

Lean bounds the likelihood by powers of the actual minimum extension score and proves uniqueness against all stochastic competitors. A finite positive scale implements any feasible signed direction. For the single-site argument a uniform approximation inequality passes weak improvement to the boundary. For the transfer Lean factors the two-column statistic, proves compensation by an anchor, multiplies site expectations and proves the sign from the channel equations. It perturbs a pendant coordinate and constructs both the deterministic switch and the stochastic competitor.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness. The placeholders in the independent Challenge specify the comparison targets.
