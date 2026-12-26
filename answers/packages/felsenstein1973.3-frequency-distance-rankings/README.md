# No frequency distance is uniformly best for likelihood tree recovery

[Felsenstein](https://pmc.ncbi.nlm.nih.gov/articles/PMC1762641/) asked which gene-frequency distance works best in place of the squared difference in the Brownian tree likelihood. The [question](../../../questions/felsenstein1973.3.json) has a negative answer if the distance must work uniformly across experiments.

No fixed decision based on observed frequencies can uniformly match the better of the Cavalli-Sforza–Edwards and Kurczynski distances in Felsenstein’s likelihood. Even a randomized rule suffers a strictly positive loss on a rooted triplet under neutral Wright–Fisher drift. The bound holds for true topology recovery and for agreement with an exact likelihood maximizer. At known parameters a likelihood ratio gives an optimal triplet metric.

## Why the ranking changes

Consider a single biallelic locus on three populations, each with four gene copies. The founding allele count is two. The sisters diverged one generation ago. Set the root age to three generations or to two. In the first experiment the chord measure wins. In the second Kurczynski’s measure wins.

For observed counts (0, 1, 3), the most likely outgroup changes from the smallest count to the largest. A rule that sees only the counts has to use the same decision probabilities in both experiments. Maximizing the combined reward separately for every observation gives an upper bound even for a randomized rule. The [paper](docs/paper.pdf) computes the exact gap and explains which nuisance profiles retain it.

## Model-specific decisions

At known parameters, divide the joint probability of the sister observations by the product of their marginal probabilities. A decreasing transform of this score gives a metric that reproduces all likelihood maximizers for distinct observations. When a pair repeats, a positive distance with zero diagonal must choose it. The paper gives an exact example where both mixed pairs have higher likelihood.

[LaTeX source](docs/paper.tex) · [Proof guide](docs/REPORT.md) · [Sources](docs/CREDITS.md) · [Lean targets](lean/palomar/DriftDistance/comparator.json)

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run the arithmetic and proof checks from the package directory.

```sh
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
