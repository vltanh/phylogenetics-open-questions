# Source, model, and novelty review

## Original question

Catalogue `svdquartets.2`, Chifman and Kubatko (2014), §4.2, asks how to recover
branch lengths and effective population sizes after topology inference from
site patterns. The primary source is
[Quartet Inference from SNP Data Under the Coalescent Model](https://pmc.ncbi.nlm.nih.gov/articles/PMC4296144/),
DOI [10.1093/bioinformatics/btu530](https://doi.org/10.1093/bioinformatics/btu530).

## Existing results that constrain the novelty claim

1. [Peng, Swofford, and Kubatko (2022), qAge](https://doi.org/10.1093/bioinformatics/btac679)
   estimates both a common mutation-scaled population size and node ages by
   composite-likelihood optimization. Existing joint estimation and
   consistency claims receive explicit credit.
2. [Kubatko, Leonard, and Chifman (2024)](https://doi.org/10.1016/j.jtbi.2024.111927)
   gives analytic time estimators for three- and four-taxon trees. The authors'
   [MOMSpeciationTimes source](https://github.com/lkubatko/MOMSpeciationTimes),
   inspected at commit `547eb830daa8af52c22e4493124ee79688e0c40f`, supplies
   `theta` to `EstimateTau0`/`EstimateTau1`. Its three-taxon probabilities
   independently agree with our moment map after changing time conventions.
   We do not redistribute their code.
3. [Kubatko et al. (2025)](https://doi.org/10.1093/evolinnean/kzaf008)
   explicitly credits qAge's common-population estimation and develops
   rate-variation and ascertainment extensions. Those extensions are not
   included in our simple inverse.
4. [Zhu and Yang (2021)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8382899/)
   studies three-species inference with separate ancestral population sizes.
   Its pooled-site nonidentifiability does not contradict this package's
   single common population restriction.

Targeted searches included the original title/question, unknown/common
population size, explicit/closed-form estimation, coalescent Fourier moments,
qAge, and the above later work. No claim of exhaustive priority certification
is made. The paper proposes the explicit image/inverse and terminal-channel
invariance for expert novelty review, not first common-population identifiability.

## Model contract

- DNA, JC69, homogeneous ancestral substitution clock, one common ancestral
  pair-coalescence rate, one sampled lineage per species.
- The full site law retains constant sites. The original term SNP is sometimes
  used differently; direct use on a variable-only alignment is not authorized
  by these formulas.
- Coalescent integrals use actual exponential pair waits and rate `3c` for
  three lineages. Ordinary JC pruning is represented explicitly before the
  integral evaluation.
- Pair/triple marginal sampling consistency follows by restricting
  [Kingman's coalescent (1982)](https://doi.org/10.2307/3213548) within each
  population and joining at speciation times. This and the standard
  exchangeability of the MSC/JC process are model background. No arbitrary-taxon
  random-tree construction is hidden in a Lean hypothesis named “identifiable.”
- In eigenvalue time units, `c=3/(2 theta)` for `theta=4 Ne mu`. The inverse
  does not remove the ordinary mutation-rate/time scaling ambiguity.
- The ratio survives independent JC channels at the leaves. This does not
  assert robustness to arbitrary lineage-specific or ancestral heterotachy.

## Stopped directions and remaining work

- **First identifiability:** parked after the qAge and 2025 source check; the
  contribution is explicitly reframed as an inverse/image characterization.
- **Arbitrary population sizes:** the early/late cancellation fails; no
  unrestricted claim is made.
- **Gamma/invariant mixtures and variable-only SNPs:** additional unknowns
  change the moments and require a different inverse.
- **Noisy practical fitting:** infeasible empirical moments are diagnosed.
  Projection, asymptotic efficiency, and benchmarks against qAge remain open.
- **Publication claim:** all results remain drafts pending human mathematical,
  novelty, and kernel review.
