# Ancestral lineages of a uniformly sampled leaf

[Research paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Finite-law checker](verify.py)

Catalogue question bienvenu2022.3 asks for the limiting number of ancestral lineages of a uniform leaf in a uniform leaf-labelled ranked tree-child network. When the network has $\ell$ leaves and $\lceil M\sqrt{\ell}\rceil$ lineages remain, the count divided by $\sqrt{\ell}$ converges to

$$
W_M=\frac{ME}{M^2+E}, \qquad E\sim\mathrm{Exp}(1), \qquad M>0.
$$

This proves Conjecture 6.6 of Bienvenu, Lambert and Steel for every positive $M$. At a cut with $M\sqrt{\ell}$ lineages, the limiting probability that more than half are ancestral to the sampled leaf is $e^{-M^2}$. The rescaled profile converges on compact intervals of positive $M$ to the curve $M\mapsto W_M$ with one shared $E$. The height of its global maximum and the number of lineages remaining there, each divided by $\sqrt{\ell}$ for the finite network, converge jointly to $(\sqrt E/2,\sqrt E)$. [Bienvenu, Lambert and Steel, Sections 2.2 and 6](https://arxiv.org/abs/2007.09701v2)

The network encoding supplies two independent uniform older parents for every new persistent lineage. Distinct occupied labels at a cut are the ancestral lineages at that rank. Janson's equation (10.11) already identifies their asymptotic law for the newest vertex of a recursive graph. The uniform birth rank of a sampled network leaf mixes that shape-two gamma parameter to a rate-one exponential. [Janson, Sections 3 and 10.1](https://arxiv.org/abs/2302.12467v2)

## Paper and Lean correspondence

| File | Verified mathematical content |
| --- | --- |
| [Frontier.lean](Frontier.lean) | Every finite parent-table sweep gives the same marked labels as the distinct endpoints of its frontier arcs. The count changes by at most one per step. |
| [Occupancy.lean](Occupancy.lean) | Counts of empty labels, the sum of occupied labels over all allocations, and the finite two-label negative-covariance inequality. |
| [UniformGamma.lean](UniformGamma.lean) | Uniform–gamma survival integral, exact ceiling-grid average, and dominated convergence for all uniformly bounded finite conditional tail probabilities in the stated range. |
| [LineageLimit.lean](LineageLimit.lean) | `fixed_birth_limit` rescales Janson's cut law. `distribution_limit` gives the explicit survival function for every real threshold. |
| [LimitLaw.lean](LimitLaw.lean) | Exact survival laws for the Mathlib gamma and exponential measures, the transformed exponential measure, and its almost-sure bounds. |
| [FullParentTable.lean](FullParentTable.lean) | `uniform_prefix` counts uniform restrictions of complete parent tables. `bls_lineage_limit` proves convergence at all real survival thresholds for the complete table and a uniform focal leaf, for every $M>0$. |
| [ProfileMaximum.lean](ProfileMaximum.lean) | `profile_peak_gap`, `profile_eq_peak_iff`, `approximate_peak_location`, and `approximate_peak_limit` prove the exact peak identity, uniqueness, and deterministic stability in height and maximizing location. |

The input `JansonCutTail` to the main Lean theorem is the continuous-threshold consequence of Janson's (10.11) and (3.11). The paper identifies its finite law through the published network encoding. The stochastic trajectory corollary uses Bienvenu, Lambert and Steel's Proposition 6.7. The paper supplies the supermartingale bound for far cuts and the probabilistic truncation proof for the global maximum. [Original conjecture](https://doi.org/10.1002/rsa.21048) · [Fixed-birth occupancy theorem](https://doi.org/10.1002/rsa.21195)

## Reproduction

Run the following commands from this directory with Lean and Mathlib v4.19.0.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
~~~

The checker compares exact rational finite laws from the parent-label process and the source's backward transition kernel at every cut for two through ten leaves. It then evaluates the kernel through 6,400 leaves and compares twelve survival probabilities to the theorem. The largest absolute errors at 100, 400, 1,600 and 6,400 leaves are 0.07311, 0.05007, 0.03096 and 0.01745, respectively.
