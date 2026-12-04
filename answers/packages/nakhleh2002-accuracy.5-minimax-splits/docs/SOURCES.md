# Sources and earlier attempts

## Formulation

Nakhleh, Moret, Roshan, St. John, Sun and Warnow, §6, manuscript p. 11, ask for quantitative limits on the accuracy achievable by any estimator across model parameters. Section 3.4 defines normalized RF error by averaging false positives and false negatives and dividing by the number of internal edges. Their outputs are binary, so this equals one minus the proportion of correct full-label internal splits. Section 4 varies diameter, taxa, sites, and JC versus Kimura two-parameter with gamma rates. [Original paper](https://psb.stanford.edu/psb-online/proceedings/psb02/nakhleh.pdf), [catalogue record](../../../../questions/nakhleh2002-accuracy.5.json)

## Primary literature

- Steel and Penny, pp. 129–132, analyze the partition-metric distribution and expected overlap for random pairs of tree shapes and labellings. The draft takes a different extremum over truth and report shapes, obtains the exact no-data minimax value, and transfers it by a common star limit at exact diameter. [Article](https://doi.org/10.1093/sysbio/42.2.126)
- Steel, equation (1), explains pointwise separation between topology models as a form of identifiability and its role in consistency. The constant-diameter argument here compares sequences of parameter points approaching the same star and yields a uniform minimax limitation. [Author paper](https://arxiv.org/abs/1501.06623)
- Fischer and Steel, Theorem 3.1, give a lower bound for resolving a short internal edge surrounded by four long pendant edges under a two-state model. Martyn and Steel, Theorem 3.1, study a long outgroup branch and distinguish clock and nonclock examples. The draft places many independent, clocked three-leaf clades on a common backbone and bounds full-label split errors even when their root states are observed. [Fischer and Steel](https://doi.org/10.1016/j.jtbi.2008.09.031), [Martyn and Steel](https://doi.org/10.1016/j.jtbi.2012.08.040)
- Roch, §§5 and 7–8, develops the elementary clocked CFN triplet mismatch bound and the short-edge information limit for three taxa. The draft uses exact root-conditioned equal-rates laws, an oracle product experiment, and binomial comparison of errors over a family of full trees. [Tutorial](https://web.math.wisc.edu/~roch/research_files/seqlen.pdf)
- Atteson gives a uniform maximum-norm distance recovery radius. The draft directly combines a smaller error margin with the equal-rates correction and the true quartet gap, then applies BUILD on triples. [Atteson](https://doi.org/10.1007/PL00008277), [Aho et al.](https://doi.org/10.1137/0210030)

## Catalogue and pull requests

No earlier answer was found at the exact ID in the catalogue or in open and closed pull requests. The related fixed-recall PR studies a long homogeneous CFN regime with internal lengths bounded below and hidden balanced subtrees. The local-quartet PR requires exact Buneman reconstruction from each quartet considered in isolation. Our lower bounds concern estimators with the full alignment and include a different, positive-internal-edge regime for the triplet family. [warnow2013.13 PR #1569](https://github.com/vltanh/phylogenetics-open-questions/pull/1569), [stjohn2003.2 PR #1617](https://github.com/vltanh/phylogenetics-open-questions/pull/1617).
