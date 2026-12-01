# Selection and literature audit

Audit date: 29 November 2026. Question: `britton2007.3`.

## Original target and scope

Britton, Svennblad, Erixon and Oxelman (2007), *Bayesian support is larger than bootstrap support in phylogenetic inference: a mathematical argument*, Mathematical Medicine and Biology 24, 401–411. DOI: [10.1093/imammb/dqm008](https://doi.org/10.1093/imammb/dqm008). [Author-hosted paper](https://staff.math.su.se/tom.britton/papers/dqm008v1.pdf).

Section 5.1 makes a Gaussian-coordinate assumption over symmetric topology regions when comparing normalized profile and integrated likelihoods. The authors discuss difficulties with pairwise distances and feasibility of distance coordinates, and do not prove the assumption for ordinary phylogenetic likelihoods. Section 5 assumes that the same topology maximizes likelihood and posterior support. Section 4 allows independent exponential branch-length priors.

Their numerical Tables 1–2 already contain outcomes inconsistent with a universal strict profile-to-posterior ordering. For example, Table 1 reports the order `mrpl < BPP` in only 3 of 5 trials for one 100-site setting; Table 2 includes proportions 7/8 and 5/6 at 1,000 sites. Consequently, the present paper explicitly credits the numerical finite phenomenon. Its contribution is a complete exact CFN certificate, a broad interval family, and a quantitative obstruction to an order-preserving approximation.

The new result fixes four equal pendant lengths and uses the binary CFN model. It does not settle the original broad Gaussian assumption, a typical-data asymptotic limit, or the source's four-state JC simulation model with all branch lengths unknown. The uniform internal-fidelity prior corresponds to an exponential branch-length prior of rate 2. All topology priors and internal-edge priors are identical.

## Closest prior literature

| Primary source | Established fact | Relation to this package |
| --- | --- | --- |
| Svennblad, Erixon, Oxelman and Britton (2006), *Fundamental Differences Between the Methods of Maximum Likelihood and Maximum Posterior Probability in Phylogenetics*, Systematic Biology 55, 116–121; [DOI](https://doi.org/10.1080/10635150500481648), [author PDF](https://staff.math.su.se/tom.britton/papers/s9.pdf) | JC examples exhibit different behavior of likelihood and posterior topology estimates, including a one-pattern setting with tied profile likelihoods. | Broad differences between maximization and integration are established prior work. The present alignment has every pattern positive and the same unique best topology under both methods. |
| Kolaczkowski and Thornton (2007), *Effects of Branch Length Uncertainty on Bayesian Posterior Probabilities for Phylogenetic Hypotheses*, Molecular Biology and Evolution 24, 2108–2118; [DOI](https://doi.org/10.1093/molbev/msm141), [primary-paper copy](https://www2.gwu.edu/~clade/bisc%20207/Kolaczkowski%20%26Thornton%20Brabch%20lenght%20Bayesian%202007.pdf) | Branch-length integration can increase or decrease topology support relative to empirical Bayes methods fixing topology-specific ML lengths. Their inverse-Felsenstein examples include correct topology recovery with reduced support. | The integration mechanism and numerical support reductions are precedents. This package supplies exact arithmetic and a continuum certificate in a specified CFN submodel. |

Searches covered the original title and DOI, Gaussian reparameterization, normalized relative/profile likelihood versus Bayesian posterior support, branch-length integration, and the source's forward citations. No exact previously published result matching the full-support witness, interval certificate and 2.5% approximation barrier was located. This is a report of the sources checked, not a guarantee of global novelty.

## Repository duplication audit

The shared audit screened all available open and closed PRs and branch-root directories, including branches without a PR, then read related candidate papers. Counts and exclusions are preserved in [selection-audit.json](selection-audit.json). There was no exact-ID PR or question-directory hit for `britton2007.3` before this work.

PR [#178](https://github.com/vltanh/phylogenetics-open-questions/pull/178) addresses `britton2007.2`: constrained-CFN bootstrap versus normalized profile likelihood, comparison (A). Its paper and selection record do not solve or attempt the Gaussian-coordinate comparison (B). A broad Bayesian-support question is recorded as remaining open there. We do not repackage that bootstrap result.

Initially considered Yang (1994) least-squares, Scotland (2015) parsimony, and Fischer (2010) questions were excluded after finding previous attempts. The detailed audit records these and other exclusions.

## What remains open

A satisfactory answer to the catalogue's general question still needs a precise coordinate map, reference measure and Jacobian, domain, error guarantee, and asymptotic regime for the usual unknown-branch-length model. A local Gaussian approximation around one topology's optimum alone does not establish the global normalized support order. The finite approximation obstruction in this package is conditional on preserving the relevant peaks and integrated masses; it does not deny all Gaussian approximations.
