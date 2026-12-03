# An information budget for shrinking phylogenetic branch priors

For `yang2005.2`, the draft assigns an internal edge a truncated exponential with nominal scale \(c n^{-\gamma}/(q\sqrt{J_e})\), where \(n\) is the number of sites, \(q\) the number of fitted internal edges and \(J_e\) a one-site Fisher information upper bound. The scales jointly allocate a common budget in information units. With the truncation cap fixed, the mean decreases as any of \(n\), \(q\) or \(J_e\) increases.

- Under a common unresolved backbone, the expected total variation between the posterior topology weights and their prior weights is at most \(\min(1, 3c n^{1/2-\gamma}/2)\), uniformly in the number of fitted edges and candidate topologies. Fixed, separated alternatives remain consistent for \(1/2<\gamma<1\).
- In fixed-generator group-based models, adding length on an edge corresponds to a random common shift on one side of its split. This contracts the full branch-length Fisher matrix. The shortest point of a length box therefore gives an exact envelope.
- For the illustrative JC69 quartet, the envelope at pendant fidelity \(1/2\) is \(376708/336765\), compared with \(5272/25515\) at \(1/3\). The shorter-branch configuration gets a smaller prior mean when the other settings are held fixed.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean map](docs/theorem-map.tsv) · [Pinned Palomar archive](submission/palomar-submission.tar.gz)

## Prior evidence and verification

Yang and Rannala ask for sample size, tree size and information to enter the prior on p. 469. Yang's 2007 three-taxon clock analysis and 2008 empirical application already supply a sample-size rule. The compound Dirichlet branch priors address tree-length accumulation. Garba et al. use the Fisher metric to describe tree-space geometry. The catalogue and all-state PR search checked the exact ID and nearby prior and star-paradox questions. The `yang2005.1` record concerns a limiting distribution under a fixed prior. [Original](https://doi.org/10.1080/10635150590945313) · [Yang 2007](https://doi.org/10.1093/molbev/msm081) · [Yang 2008](https://doi.org/10.1098/rstb.2008.0164) · [Compound branch priors](https://doi.org/10.1093/molbev/msr210) · [Information geometry](https://doi.org/10.1007/s00285-021-01553-x)

```sh
python3 -B checks/information.py checks/quartet.json --sites 1000 --constant 0.1
python3 -B checks/verify.py
```

The checker verifies 6,048 rational split-noise distribution and derivative identities, 84 directional Fisher inequalities, 32 quartet box corners and 21 finite posterior-sample calculations. The polynomial-cost closed upper bound in the manuscript is conservative. The exact calculator uses state-label symmetry to reduce the site-pattern sum.

The finite guarantee is for common collapsed distributions, including a common nuisance mixture with uniform envelopes. It uses fixed design bounds or a separate calibration source. Same-data estimation of those bounds and biological tuning of \(c\) remain open. The Lean project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. It has eight unfinished proofs. Lean and Comparator execution were deferred.

Ziheng Yang and Bruce Rannala posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematics, calculator, checks and draft Lean statements.
