# When can traceback preserve the cost of computing a score?

`myers1988.1` · [Myers and Miller, Discussion, p. 17](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/dde1976e3f7e195c1c29da22aaff95db657829df/papers/lean4-phylo-alignment/myers1988/paper.pdf#page=7) · [Catalogue question](../../../questions/myers1988.1.json)

Can every cost-only alignment algorithm yield a Hirschberg variation that recovers an optimal alignment with the same asymptotic time and space?

## Explicit scripts

A [draft](../../../answers/packages/myers1988.1-script-cost/docs/paper.pdf) gives a negative answer for the paper’s integer script interface. It charges for each replacement, including an exact match. With lengths given, a fixed legal scoring rule has a constant-time scalar algorithm but requires linear output on equal lengths. For packed binary input the separation also holds with positive mismatch cost and positive optimum. The argument leaves open variants with compressed output or a compulsory linear time charge. [Proof map and implementations](../../../answers/packages/myers1988.1-script-cost/README.md) · [Scope](../../../relationships/myers1988.1--answer--myers1988.1-script-cost.json)

## Linear space and sufficient conditions

The [introduction](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/dde1976e3f7e195c1c29da22aaff95db657829df/papers/lean4-phylo-alignment/myers1988/paper.pdf#page=1) asks about linear space separately. For affine costs, the draft bounds both the working rows and the pending tasks by a linear function of the shorter length. [Published traceback methods](../../../answers/packages/myers1988.1-traceback-bounds/README.md) give simultaneous time and space bounds under hypotheses on cut profiles, scoring or wavefronts. [Scope](../../../relationships/myers1988.1--literature--myers1988.1-traceback-bounds.json)
