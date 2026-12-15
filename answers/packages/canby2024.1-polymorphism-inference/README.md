# Tree and parameter inference for set-valued lexical characters

**Partial answer to `canby2024.1`.** Under a common lexical clock without borrowing or homoplasy, average linkage on exact match, Jaccard similarity or independent uniform agreement consistently recovers the rooted genetic tree. For split depths $0\le u<v\le H$ each mean increases by at least $c\lambda(v-u)\exp[-\lambda u-(\lambda+d_2)(2H-v-u)]$, with $c=1,2/3,1/4$ respectively. Here $\lambda>0$ is the birth rate and $d_2$ the total death rate at size two. The gap gives a finite-character robustness bound. Specified contacts and homoplasy rules with finite memory at each truncation admit certified additive-accuracy joint likelihood fitting on effective compact domains under a uniform birth-attempt envelope. Time can trade off against rate, and contact probability against susceptibility, without changing the law.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean](lean/Polymorphism/Main.lean) · [Numerical checks](checks/check.py)

Canby, Evans, Ringe and Warnow ask about joint inference in [Section 7](https://tandy.cs.illinois.edu/Canby-Transactions2024.pdf#page=22). Their [correction](https://doi.org/10.1111/1467-968x.70018) concerns binary-encoding experiments.

## Comparing split times

On each path, number the successive births. At a split, only labels born up to that point can contribute to the overlap between tips. Positivity of the resulting similarity matrices bounds the effect of delaying the split. When the shared path gains a fresh label and both tips retain the resulting pair of labels, the Jaccard score rises from $1/3$ to $1$. The probability of this event gives the explicit lower bound.

The clock argument treats constant birth rates, optional caps and arbitrary finite size-dependent death rates with suppression at size one. Perturbations are controlled by a coupling bound. The likelihood construction certifies an additive approximation for specified kernels and effective compact parameter domains. Identifiability after normalization, efficient fitting and recovery under unrestricted transfers or lineage-specific rates remain open.

## Reproducing the checks

Run the numerical checks from the package directory. The tests compare an explicit birth budget on each segment with an independent calculation tracking ancestral labels at cap two. They check the gap, Poisson tail bound and time rescaling.

```sh
python3 -B checks/check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Lean proves convergence of the segment-budget laws and the depth-dependent and uniform clock bounds, the deterministic triple and merge comparisons, the uniformization and continuation error estimates, finite mesh optimization and the transition and contact rescaling identities. The manuscript relates the limit to unrestricted paths, applies concentration and clade induction, constructs the finite contact likelihood and derives statistical nonidentifiability.

The [Challenge](lean/palomar/Polymorphism/Challenge.lean) holds statement placeholders for the [comparator](lean/palomar/Polymorphism/comparator.json). The [Solution](lean/palomar/Polymorphism/Solution.lean) imports the proved declarations from `Polymorphism.Main`. The audit checks the library and Solution. [Formalization metadata](lean/palomar/Polymorphism/formalization.yaml) records the scope.

| Declaration in `Polymorphism` | Manuscript |
|---|---|
| `clock_similarity_gap` | Theorem 1, uniform bound with the weaker Jaccard coefficient 1/2 |
| `depth_similarity_gap` | Theorem 1, segment limit and depth-dependent bound |
| `preserve_close_pairs` | Proposition 2, strict triple comparison |
| `linkage_preference` | Proposition 2, average-linkage merge inequality |
| `interval_error` | Theorem 3, continuation error across an interval |
| `uniformization_tail` | Theorem 3, entrywise Poisson truncation |
| `mesh_maximum` | Theorem 3, deterministic mesh guarantee |
| `time_rate_symmetry` | Proposition 4, transition identity |
| `susceptibility_symmetry` | Proposition 4, transmission identity |
