# Literature · Kingman robustness and exact finite genealogy error

Kingman asked how broadly his fixed-sample coalescent approximates genealogies in large populations. For independent exchangeable generations in a haploid Cannings population, the answer is a necessary and sufficient condition. The probability that three specified lineages merge in one generation must be negligible compared with the pair-merger probability. [Original question, p. 236](https://doi.org/10.1016/0304-4149(82)90011-4) · [Kingman’s follow-up](https://doi.org/10.2307/3213548) · [Möhle’s criterion](https://doi.org/10.1239/aap/1013540343)

The manuscript gives an exact finite-sample total variation distance for the full ranked Wright–Fisher genealogy, including its integer holding durations. The comparator uses Kingman’s coalescent with the two-lineage rate matched exactly. **Each holding duration is rounded upward separately.** Under this convention the total error equals the probability of observing a multiple or simultaneous merger anywhere in the Wright–Fisher genealogy. It is the smallest possible error among comparators with single binary mergers and stagewise geometric durations. [Manuscript](docs/paper.pdf) · [LaTeX](docs/paper.tex)

The result applies for every population size and sample size. For other exchangeable reproduction laws, the paper characterizes when the ranked and duration-recorded errors coincide and gives a product formula for Hellinger affinity. It credits Melfi and Viswanath for the Wright–Fisher merger probabilities and their cubic-root sample-size threshold. [Single-binary genealogies](https://doi.org/10.1016/j.tpb.2018.04.001) · [Critical Poisson estimate](https://doi.org/10.1016/j.tpb.2018.09.005)

## Reproduction

Run `python3 checks/verify.py`. For ten sampled individuals in a population of 100, the exact error is approximately 0.43559682. The implementation computes the Wright–Fisher distance in a single pass and supplies exact rational intervals for general comparisons with rational stage probabilities. The checks enumerate parent assignments through six parents, evaluate 1,225 finite stage inequalities and sum binary-history overlaps with tail control. [Implementation](checks/genealogy.py) · [Tests](checks/verify.py)

## Formalization

There are **18 uncompiled Lean targets and seven direct implementation proof holes**. The standalone package is `packages/kingman1982.1`, with project root `lean`. [Source audit](docs/REPORT.md) · [Metadata](lean/palomar/MergerError/formalization.yaml)
