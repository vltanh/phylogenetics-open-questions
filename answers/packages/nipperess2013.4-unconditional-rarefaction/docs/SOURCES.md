# Primary-source and novelty audit

Search date: 29 November 2026. Searches are bounded and do not certify research priority.

## Original question and subsequent partial answer

1. **Nipperess and Matsen (2013)**, *The mean and variance of phylogenetic diversity under rarefaction*, Methods in Ecology and Evolution 4, 566-572. DOI: https://doi.org/10.1111/2041-210X.12042 . Full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC3699894/ . The final discussion explicitly asks to extend the conditional results to the unconditional-variance framework of Colwell et al. (2012). The paper distinguishes rooted from unrooted PD. Our PD is rooted.
2. **Colwell et al. (2012)**, *Models and estimators linking individual-based and sample-based rarefaction, extrapolation and comparison of assemblages*, Journal of Plant Ecology 5, 3-21. DOI: https://doi.org/10.1093/jpe/rtr044 . Author PDF: https://www.robertkcolwell.org/publications/6855.pdf . The paper supplies approximate unconditional variance estimators for species richness. It defines the original-sample versus conditional-subsample distinction motivating this question.
3. **Chao, Chiu, Hsieh, Davis, Nipperess and Faith (2015)**, *Rarefaction and extrapolation of phylogenetic diversity*, Methods in Ecology and Evolution 6, 380-388. DOI: https://doi.org/10.1111/2041-210X.12247 . Primary full text: https://besjournals.onlinelibrary.wiley.com/doi/full/10.1111/2041-210X.12247 . Section "A reference sample of size n" assumes multinomial sampling; Section "Rarefaction" identifies the unique minimum variance unbiased mean-curve estimator and explicitly uses a bootstrap for unconditional variance. Appendix S2 is identified as the bootstrap description. This is a **partial literature answer**, not a new result of our draft.

## General statistical results that are prior art

4. **Hoeffding (1948)**, *A class of statistics with asymptotically normal distribution*, Annals of Mathematical Statistics 19, 293-325. DOI: https://doi.org/10.1214/aoms/1177730196 . General U-statistic means and overlap-based variance are classical. Our finite-law proof is self-contained and does not assume Hoeffding's theorem in Lean.
5. **Wang and Lindsay (2014)**, *Variance estimation of a general U-statistic with application to cross-validation*, Statistica Sinica 24, 1117-1141. Primary article page: https://www3.stat.sinica.edu.tw/sstest/j24n3/J24N34/J24N34.html . Full PDF: https://www3.stat.sinica.edu.tw/sstest/oldpdf/A24n34.pdf . The general unbiased variance estimator for kernel order at most half the sample size is already known; its existence is not our novelty claim.
6. **Fuchs, Hornung, Boulesteix and De Bin (2020)**, *On the asymptotic behaviour of the variance estimator of a U-statistic*, Journal of Statistical Planning and Inference 209, 101-111. DOI: https://doi.org/10.1016/j.jspi.2020.03.003 . Author bibliography with full bibliographic entry: https://mathiasfuchs.com/publications.html ; institution record: https://epub.ub.uni-muenchen.de/74848/ . The abstract expressly treats unbiased U-statistic variance estimation as known. We do not claim this general principle.

## What is claimed, and what is not

The proposed contribution is a specialization with an explicit, exact **branch-count evaluation** of unconditional covariance at two depths, and a sharp **necessity** argument for actual PD using one fixed positive-edge two-tip tree. Conditional BWPD covariance and the generic U-statistic estimator are not claimed as new. The formulas are valid for every finite cut family and real weights, including rooted phylogenetic PD; tree laminarity is not needed for the proof.

Queries included the exact catalogue ID; "phylogenetic diversity" with "unconditional variance", "analytic", "variance estimator" and "U-statistic"; "rarefaction" with "unbiased variance"; and general U-statistic covariance/variance estimator searches. Both search engines were used and the original and subsequent primary papers were inspected. No primary publication with this explicit PD count formula and sharp positive-edge obstruction was identified. That negative search finding is not proof of originality.
