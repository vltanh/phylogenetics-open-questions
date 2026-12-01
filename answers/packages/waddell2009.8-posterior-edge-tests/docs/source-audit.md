# Source and selection audit

Audit date: November 29, 2026.

## Selected question

`waddell2009.8` asks about the utility, power and calibration of comparing posterior reconstructed edge tables to their fitted expectations, then summing edge discrepancies. Source: Waddell, Ota and Penny, *Measuring Fit of Sequence Data to Phylogenetic Model: Gain of Power Using Marginal Tests*, Journal of Molecular Evolution 69 (2009), 289–299, discussion p. 297. DOI: https://doi.org/10.1007/s00239-009-9268-8.

The accessible author manuscript explicitly proposes summing conditional site reconstructions for each edge, then testing each observed/expected pair. It uses a GTR expectation. Our CFN results are a partial answer in a stationary reversible subclass with a different alphabet; they do not settle the four-state GTR question.

Source text: https://www.academia.edu/54491837/Measuring_Fit_of_Sequence_Data_to_Phylogenetic_Model_Gain_of_Power_Using_Marginal_Tests. Bibliographic record: https://pubmed.ncbi.nlm.nih.gov/19851702/.

## Earlier candidate excluded because already solved

`waddell2009.7` asks for maximum-weight nonintersecting leaf paths. Arnold and Stadler's 2010 *Polynomial algorithms for the Maximal Pairing Problem: efficient phylogenetic targeting on arbitrary trees* explicitly solves maximum-weight **edge-disjoint** leaf-path selection on arbitrary multifurcating trees in `O(n^4 log n)` time, using tree dynamic programming with auxiliary maximum-weight matching. It also provides software. This is the requested optimization problem, so it was excluded rather than repackaged as a new result.

- Primary article: https://pmc.ncbi.nlm.nih.gov/articles/PMC2902485/
- DOI: https://doi.org/10.1186/1748-7188-5-25

`gu1995.1` was briefly screened as an alternative but not developed. Existing invariant-plus-gamma identifiability and improved-optimization literature make a generic near-invariant nonidentifiability observation insufficiently specific.

## What is classical

- Posterior score/EM self-consistency: Dempster, Laird and Rubin (1977), https://doi.org/10.1111/j.2517-6161.1977.tb01600.x; Louis (1982), https://doi.org/10.1111/j.2517-6161.1982.tb01203.x.
- Finite randomization/rank arguments: Hoeffding (1952), https://doi.org/10.1214/aoms/1177729436. Our finite proof is included rather than claiming invention of conditional tests.
- Gaussian quadratic-form distributions: Imhof (1961), https://doi.org/10.1093/biomet/48.3-4.419. The Gaussian interpretation is background, not part of the new finite Lean theorem package.

## Candidate contribution and novelty limit

The search found no earlier derivation of the exact unequal-branch posterior-edge residual kernel, its negative cubic Fourier coefficient, the displayed interior covariance obstruction, or the rational fitted statistic and conditional tail algorithm. This is a source-audited draft novelty assessment, not a guarantee that no related result exists.

The inspected current repository directories and PR inventory did not contain a previous attempt on `waddell2009.8`. Previously developed Neyman pairwise sufficiency, fixed-TN93 bounds, PoMo Lie structure, covarion identifiability and adjacent model questions were excluded.

## Remaining scope

1. General four-state GTR posterior-edge null laws and fitted nuisance correction.
2. Tests against complement-symmetric misspecification, which conditioning necessarily removes.
3. Fast exact tail evaluation with a growing number of taxa; the all-tree finite validity theorem does not imply polynomial-time enumeration.
4. Full Lean elaboration/kernel/Comparator execution and independent human novelty review.
