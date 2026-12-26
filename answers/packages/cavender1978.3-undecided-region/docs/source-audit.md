# Source audit

## Related questions

- [PR 131](https://github.com/vltanh/phylogenetics-open-questions/pull/131), `cavender1978.5`: sequential CFN quartet evidence. This package does not repeat its sequential two-site e-process construction.
- [PR 177](https://github.com/vltanh/phylogenetics-open-questions/pull/177), `cavender1981.4`: filtered-parsimony calibration under a different ascertainment model.
## Primary literature and access

| Source | What was established | Access/relationship |
|---|---|---|
| Cavender, *Taxonomy with confidence* (1978), DOI [10.1016/0025-5564(78)90089-5](https://doi.org/10.1016/0025-5564(78)90089-5) | Original four-species confidence-test motivation. The precise question is the repository transcription, section “The Test,” p. 275. | Original abstract retrieved. Full-text request returned 403; full article not read. |
| Cavender erratum (1979), DOI [10.1016/0025-5564(79)90091-9](https://doi.org/10.1016/0025-5564(79)90091-9) | An erratum exists. Later bibliography page numbers disagree (308/309), so the manuscript cites the DOI without a page number. | Full erratum inaccessible; its contents are not asserted. |
| Felsenstein, *Confidence limits on phylogenies with a molecular clock* (1985), DOI [10.2307/sysbio/34.2.152](https://doi.org/10.2307/sysbio/34.2.152) | Describes and corrects Cavender's numerical table, and discusses worst-case confidence testing. | Publisher abstract and indexed full-text passage around p. 153 inspected. No numerical table is reused. |
| Chow, *On optimum recognition error and reject tradeoff* (1970), DOI [10.1109/TIT.1970.1054406](https://doi.org/10.1109/TIT.1970.1054406) | Classical statistical rejection-option theory predates this work. | [Author's institution record](https://research.ibm.com/publications/on-optimum-recognition-error-and-reject-tradeoff) and publisher abstract inspected. No general rejection principle claimed as new. |
| Still, *Discretization in semi-infinite programming: the rate of convergence* (2001), DOI [10.1007/s101070100239](https://doi.org/10.1007/s101070100239) | Discretization and convergence/error control are established optimization ideas. | [University record](https://research.utwente.nl/en/publications/discretization-in-semi-infinite-programming-the-rate-of-convergen/) and [author preprint](https://ris.utwente.nl/ws/portalfiles/portal/5113186/1565.pdf) identified; abstract inspected. The present explicit bound is derived directly. |
| Malloy, Tripathy and Nowak, *Optimal Confidence Regions for the Multinomial Parameter*, [arXiv:2002.01044](https://arxiv.org/abs/2002.01044), revised 2021 | Minimum average-volume multinomial confidence regions have existing theory. | Primary arXiv record and abstract inspected. Their parameter-region target differs from wrong-topology commitment in the stated CFN family. |

## Model

Minimax regret needs no weights on tables and compares only rules obeying the same global error constraint. The results use randomized quartet rules, a fixed branch vector across independent CFN sites and a prescribed error level. They leave the exact deterministic design and the choice among losses open.
