# Approximation resistance for rooted triplet consistency on bounded-level networks

For every fixed level $k$ and tolerance $\epsilon>0$, Unique Games hardness separates distinct, unweighted triplet sets on which a tree displays at least $1-\epsilon$ of the input from sets on which every level-$k$ network displays at most $\tau_k+\epsilon$. Here $\tau_k$ is the limiting optimal fraction of the full triplet profile. Conditional on Unique Games, $\tau_k$ is the supremum of polynomial-time approximation factors relative to the instance optimum. The factor is attained at level zero and level one. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

Chatziafratis and Makarychev prove the tree hardness threshold of $1/3$. Byrka and colleagues give the constructive finite-profile level-one guarantee, and Chao and colleagues evaluate its limit as $2(\sqrt3-1)/3$. The bounded-level extension uses graph expressions with finitely many marked transition types, a fixed ordering payoff, and deterministic finite-field thinning of rational weights. [Tree hardness](https://arxiv.org/abs/2212.12765) · [Algorithm](https://doi.org/10.1016/j.jda.2009.01.004) · [Level-one limit](https://doi.org/10.1007/978-3-642-29952-0_21)

```sh
python -B checks/check.py
python -B checks/review.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The standalone archive puts the Lake project at the archive root. Lean verifies marked-piece composition, the finite type bound, finite-field row orthogonality, and the arithmetic for rounding, normalizing discrepancy and separating approximation factors. [Verification scope](docs/REPORT.md) · [Comparator](lean/palomar/RelativeTriplets/comparator.json)
