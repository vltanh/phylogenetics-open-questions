# The star-tree and product-mixture consequence

Cryan, Goldberg and Goldberg use *pure distribution* for a product of $n$ arbitrary Bernoulli laws in §1.3 on PDF p. 4. A mixture chooses one of $j$ such laws once, then draws all coordinates independently given that choice. It is precisely the binary-output subcase of a $j$-state star tree. The root stores the chosen component and the $i$th pendant edge uses its row for the component's $i$th marginal. [Original paper, §1.3](https://doi.org/10.1109/SFCS.1998.743494)

For every fixed $k$, Feldman, O’Donnell and Servedio give a learner in Theorem 1 for any mixture of $k$ product laws on the binary cube. Their Theorem 2 allows any fixed coordinate alphabet size $b$. In time $\mathrm{poly}(n/\eta)\log(1/\delta)$ the algorithm returns a mixture of $k$ such product laws having $\mathrm{KL}(P\|Q)\le\eta$ with probability at least $1-\delta$. Its exponent depends on the fixed parameters. The result permits arbitrary mixture weights and coordinate probabilities, including coincidences between components. [Feldman, O’Donnell and Servedio, Theorems 1–2](https://www1.cs.columbia.edu/~rocco/Public/FOS-discrete-distributions-journal-final.pdf#page=4)

Set $k=j$ and $b=2$ for the original pure distributions, or $k=b=j$ for the full star model. A returned mixture directly supplies the root weights and each pendant stochastic matrix of a valid $j$-state tree. For binary outputs with $j>2$, give every extra output symbol probability zero. Pinsker's inequality gives $\|P-Q\|_1\le\sqrt{2\mathrm{KL}(P\|Q)}$ for natural logarithms, and choosing $\eta=\varepsilon^2/2$ gives the required error on the same success event. This settles the stated mixture consequence for every fixed $j$. It uses conditional independence of all leaves given the single root. The general-tree learning question and its conditional obstruction are documented [separately](README.md).

## From the KL guarantee to a star tree

[Mathematical note](docs/paper.pdf) · [TeX](docs/paper.tex) · [Examples](check.py) · [Lean statements](lean/palomar/StarMixture/Solution.lean)

Lean proves finite Pinsker with the support condition, optimality of the coefficient, normalization of the mixture and its extended rows, preservation of full L¹ distance and the deterministic error implication for the output star. The existence of the learning algorithm, its confidence and its polynomial running time are the published inputs.

Every positive target mass must have a positive hypothesis mass. Finite forward KL divergence ensures this on the success event. Repeated components and zero weights are allowed.

Run from this directory using Python 3.10 or later with assertions enabled.

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The tests use rational masses for the star and floating point for logarithms. The [independent challenge](lean/palomar/StarMixture/Challenge.lean) contains placeholders for the statements in the [comparator configuration](lean/palomar/StarMixture/comparator.json). The audit checks the library and solution.

| Declaration in `StarMixtureChallenge` | Mathematical note |
|---|---|
| `phi_nonneg` | Lemma 2, scalar minimum at one |
| `scalar` | Lemma 2, inequality (1) and the zero case |
| `dual` | Lemma 2, square completion |
| `pinsker` | Lemma 2, normalized laws |
| `transfer` | Section 2, choice of tolerance |
| `law_prob` | Section 2, normalization of product mixtures |
| `row_on` | Section 2, the row on the embedded alphabet |
| `row_prob` | Section 2, extended stochastic rows |
| `star_on` | Section 2, mass of an embedded pattern |
| `star_off` | Section 2, mass outside the image |
| `star_prob` | Section 2, the star distribution |
| `star_error` | Section 2, preservation of full distance |
| `star_transfer` | Section 2, conditional success guarantee |
| `best` | Lemma 2, optimal coefficient on binary laws |
