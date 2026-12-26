# Sources, selection, and scope

## Original problem

Zhang, Rabiee, Sayyari and Mirarab (2018), *ASTRAL-III: polynomial time species tree reconstruction from partially resolved gene trees*, DOI [10.1186/s12859-018-2129-y](https://doi.org/10.1186/s12859-018-2129-y), Discussion / Accuracy. The paper explicitly asks for consistency conditions after nonrandom contraction of low-support gene-tree branches. Primary full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC5998893/ .

## Background checked

- Mirarab et al. (2014), *ASTRAL: genome-scale coalescent-based species tree estimation*, DOI [10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462). Source of the quartet-score objective and standard uncontracted MSC consistency. Primary article: https://academic.oup.com/bioinformatics/article/30/17/i541/200803 .
- Zhang and Mirarab (2022), *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species Trees*, DOI [10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215). We credit its support/branch-length weighting theory and do not claim that our topology-only kernels cover its hypotheses. Primary full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC9750496/ .
- Allman, Degnan and Rhodes (2013), STAR generalizations, and Degnan (2013), *Evaluating variations on the STAR algorithm for relative efficiency and sample sizes needed to reconstruct species trees*. Prior analytic comparisons of node numberings made this a weaker new target than the precise contraction obstruction.

The linked primary sources and targeted searches were checked on 2026-11-29 and 2026-11-30. No matching split-size marginal obstruction was found in this bounded search; this is not a claim of exhaustive priority clearance.

## Prior work screened

The repository's earlier PRs already treat STAR sampling corrections, clade-only STAR reconstruction, several MDC and GLASS questions, and clade-invariant variance/sign calibration. The older `allman2011-clades.2` route overlaps PR #36. PR #267 studies the approximation ratio when the search is restricted to input splits under the same quartet objective. Here the contraction changes the gene-tree quartet scores themselves.

## Attempts and decisions

1. A generic channel argmax condition would leave the biological model bridge open, so it was not used as the main contribution.
2. A concrete six-taxon construction gave a full-score reversal. Both proper nonempty deterministic split-size rules are unsafe.
3. The same proof extends to every strictly unequal randomized marginal pair, permitting correlated edge decisions. This strengthening adds a quantitative positive gap and explicit finite lengths.
4. A conditioning audit exposed a necessary model clarification: the contraction kernel must use the observed topology plus independent randomness. Mere unconditional marginals can change after conditioning on the protected-cherry event. The manuscript and model now state this restriction explicitly.
5. The diagonal randomized case `p=q` was parked. Equal edge marginals do not control survival of a quartet supported by several edges. No consistency assertion is made for that case.

## Still open

Actual bootstrap/SH/support contraction thresholds; sequence error; thresholds varying with the number or length of loci; general topology-dependent kernels; equal nontrivial size marginals; and all details of ASTRAL-III's heuristic constraint-space construction remain outside this result. The main catalogue question should remain **partial**.
