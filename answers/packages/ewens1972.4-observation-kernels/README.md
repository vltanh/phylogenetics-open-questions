# Exact neutrality tests when an assay merges alleles

**Claimed for a supplied finite observation channel independent of the mutation parameter.** Ewens asked how his sampling analysis changes when a laboratory method reports distinct alleles as identical. For every such channel we give the observed likelihood, the coarsest sufficient summary, a finite exact-size check, and a necessary and sufficient condition for an exact test to have power above its size against a specified alternative. The fair two-mobility example shows how observed allele counts lose sufficiency. [Question ewens1972.4](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv) · [Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

## Computing the test

For each possible report and each latent allele count, accumulate the Ewens partition weights times the probability of that report. The resulting row gives the coefficients of its likelihood numerator. Normalize a nonzero row by its sum. Two reports can share a sufficient-summary value exactly when these normalized rows agree. Within each class the exact conditional probabilities are proportional to the original row sums.

For a rejection rule to have exact size at every concentration, its deviations from the target size must sum to zero against every coefficient column. For any target size strictly between zero and one, a specified alternative admits power above size exactly when its report probability vector lies outside the column span. The proof constructs a bounded randomized test from a separating linear functional.

The companion [Python implementation](checks/verify.py) computes these rows from rational channel probabilities, normalizes profiles, checks exact size on a selected cell, and decides whether a specified alternative admits power by rational Gaussian elimination. It enumerates the labelled set partitions, so its cost grows with the Bell number. The example assigns each distinct allele a fair mobility label and pools all its copies there. With four genes, reports of sizes 3+1 and 2+2 have the same observed allele count. Their probability ratio changes from 20/9 at concentration one to 2 at concentration two.

## Prior work and scope

- Ewens used the number of distinct alleles to remove the mutation parameter under perfect resolution, and identified the limitation on page 105. The channel here describes the conditional probability of each report for each true sample partition. An unrestricted unknown channel can produce any one prescribed report law at every concentration. Even a pure merger can collapse all copies into a single observed class. [Ewens (1972)](https://doi.org/10.1016/0040-5809(72)90035-4)
- Ohta and Kimura addressed electrophoretic collisions by modeling mutations as steps in charge space. Their result estimates detectable diversity under a specified biological process. Our channel gives exact statistical inference whenever its probabilities are supplied. Deriving a parameter-independent channel from charge evolution, or estimating its probabilities from laboratory measurements, requires separate work. [Ohta and Kimura (1973)](https://doi.org/10.1017/S0016672300012994)
- Minimal sufficiency through proportional likelihoods and exact-size similar tests are classical. Slatkin supplied an exact neutrality test for fully resolved alleles. Here a matrix with at most sample size plus one columns gives the minimal summary, similarity equations and power criterion after a report channel has acted. [Lehmann and Scheffé (1950)](https://doi.org/10.1007/978-1-4614-1412-4_23) · [Slatkin (1994)](https://doi.org/10.1017/S0016672300032560)
- Independent class labels on an Ewens partition are an urn model. The two-mobility example has beta-binomial named class totals. The independent check compares the folded urn formula against direct partition-and-mobility enumeration for sample sizes zero through seven at three concentrations. [Blackwell and MacQueen (1973)](https://doi.org/10.1214/aos/1176342372)

The catalogue, existing drafts and pull requests were searched for the question identifier, Ewens sampling, electrophoretic lumping and neutrality tests. Searches of the primary literature also covered incomplete allele identification, apparent classes, non-diffuse base measures, exact neutrality tests and minimal sufficiency. We found earlier answers for specific models and classical ingredients for the analysis. We did not locate a prior statement giving both the coefficient-profile and specified-alternative power characterizations for every finite channel.

## Paper and verified statements

| Manuscript | Lean source | Contents |
| --- | --- | --- |
| Theorem 1 | [Law](lean/ObservedEwens/Law.lean) | Ewens normalization, marginal law, coefficients and their support |
| Theorem 2 | [Conditioning](lean/ObservedEwens/Conditioning.lean) | Proportional likelihoods and all sufficient summaries |
| Theorem 3 | [Conditioning](lean/ObservedEwens/Conditioning.lean) | Exact-size equations on any cell |
| Theorem 4 | [Power](lean/ObservedEwens/Power.lean) | Existence of increased power at a specified alternative |
| Theorem 5 | [Mobility](lean/ObservedEwens/Mobility.lean) | Perfect reporting, fair mobility collisions and unrestricted unknown channels |

The independent [Challenge](lean/palomar/ObservedEwens/Challenge.lean) and [Solution](lean/palomar/ObservedEwens/Solution.lean) expose fourteen matching statements. All passed Lean, nanoda, and con-ron through Comparator. The audit checked all 141 project and Solution declarations transitively against the three standard Lean axioms. [Statement alignment and metadata](lean/palomar/ObservedEwens/formalization.yaml) · [Credits](docs/CREDITS.md)

## Reproduction and submission

From the root of the question package, run the independent rational check and build the paper and proofs.

```sh
python3 checks/verify.py
tectonic docs/paper.tex
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ObservedEwens/comparator.json
```

For Palomar use the entire question directory as the source tree, including its [license](LICENSE). The Lake project is `lean`, Comparator uses `lean/palomar/ObservedEwens/comparator.json`, and the metadata file is `lean/palomar/ObservedEwens/formalization.yaml`. Comparator expects `nanoda_bin` and `con-ron` on the path.
